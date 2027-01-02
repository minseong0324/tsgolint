package no_misleading_return_type

import (
	"strings"

	"github.com/microsoft/TypeScript/tsc/shim/ast"
	"github.com/microsoft/TypeScript/tsc/shim/checker"
	"github.com/microsoft/TypeScript/tsc/shim/jsnum"
	"github.com/typescript-eslint/tsgolint/internal/utils"
)

// typescript-eslint matches overloads by key, even across static and instance
// members with distinct symbols.
type memberKey struct {
	name  string
	known bool
}

// typescript-eslint also reads keys through objects, arrays and calls. A key
// left unknown here may therefore equal any other key there.
func (k memberKey) matches(other memberKey) bool {
	return !k.known || !other.known || k.name == other.name
}

func (c *analysis) memberKey(member *ast.Node) memberKey {
	if ast.IsConstructorDeclaration(member) {
		return memberKey{"constructor", true}
	}
	name := member.Name()
	switch name.Kind {
	case ast.KindPrivateIdentifier:
		return memberKey{strings.TrimPrefix(name.Text(), "#"), true}
	case ast.KindComputedPropertyName:
		text, known := utils.GetStaticStringValue(c.ctx.TypeChecker, name.Expression())
		return memberKey{text, known}
	}
	return memberKey{name.Text(), true}
}

func (c *analysis) isOverloaded(member *ast.Node) bool {
	signatures := c.overloads[member.Parent]
	return len(signatures) > 0 && (c.overload(member) != nil || utils.Some(signatures, c.memberKey(member).matches))
}

// Pair an overload signature with its implementation in the same scope.
func (c *analysis) overload(node *ast.Node) *ast.Node {
	if symbol := c.ctx.TypeChecker.GetSymbolOfDeclaration(node); symbol != nil {
		for _, decl := range symbol.Declarations() {
			if decl.Kind == node.Kind && decl.Parent == node.Parent && (decl.Body() == nil) != (node.Body() == nil) {
				return decl
			}
		}
	}
	return nil
}

func (c *analysis) shouldSkipFunction(node *ast.Node) bool {
	tc := c.ctx.TypeChecker
	switch node.Kind {
	case ast.KindFunctionDeclaration:
		return c.overload(node) != nil
	case ast.KindGetAccessor:
		// A setter with an unannotated parameter takes its type from the getter.
		if symbol := tc.GetSymbolOfDeclaration(node); symbol != nil {
			setter := ast.GetDeclarationOfKind(symbol, ast.KindSetAccessor)
			if setter != nil && utils.Every(setter.Parameters(), func(param *ast.Node) bool { return param.Type() == nil }) {
				return true
			}
		}
	}

	// Field initializers and object property values have a separate function node.
	member := node
	if parent := ast.WalkUpParenthesizedExpressions(node.Parent); ast.IsPropertyDeclaration(parent) || ast.IsPropertyAssignment(parent) {
		member = parent
	}
	parent := member.Parent
	if ast.IsClassLike(parent) {
		if ast.HasDecorators(parent) || ast.HasSyntacticModifier(member, ast.ModifierFlagsDecorator|ast.ModifierFlagsOverride) {
			return true
		}
		c.indexFile()
		if node == member && c.isOverloaded(member) || c.hasClassContract(member) {
			return true
		}
	}
	return ast.IsObjectLiteralExpression(parent) && tc.GetContextualType(parent, checker.ContextFlagsNone) != nil ||
		tc.GetContextualType(node, checker.ContextFlagsNone) != nil
}

func (c *analysis) hasClassContract(member *ast.Node) bool {
	name := member.Name()
	if ast.IsPrivateIdentifier(name) {
		return false
	}
	tc := c.ctx.TypeChecker
	class := member.Parent
	if !ast.HasSyntacticModifier(member, ast.ModifierFlagsPrivate) &&
		(ast.HasAbstractModifier(class) || c.baseClasses.Has(tc.GetSymbolOfDeclaration(class))) {
		return true
	}

	symbol := tc.GetSymbolOfDeclaration(member)
	if symbol == nil || utils.GetHeritageClauses(class) == nil {
		return false
	}
	matchesIndex := func(index *checker.IndexInfo) bool {
		key := index.KeyType()
		if utils.IsTypeFlagSet(key, checker.TypeFlagsString|checker.TypeFlagsNumber) && jsnum.IsNumericLiteralName(symbol.Name()) {
			return true
		}
		if ast.IsComputedPropertyName(name) {
			return tc.IsTypeAssignableTo(tc.GetTypeAtLocation(name.Expression()), key)
		}
		// Ordinary names can also match a template literal index signature.
		return !utils.IsTypeFlagSet(key, checker.TypeFlagsNumber|checker.TypeFlagsESSymbol)
	}
	static := ast.HasStaticModifier(member)
	hasMember := func(base *ast.Node) bool {
		if static {
			base = ast.GetHeritageClauseElementName(base)
		}
		t := tc.GetTypeAtLocation(base)
		return tc.GetPropertyOfType(t, symbol.Name()) != nil ||
			!static && utils.Some(tc.GetIndexInfosOfType(t), matchesIndex)
	}
	return utils.Some(ast.GetExtendsHeritageClauseElements(class), hasMember) ||
		!static && utils.Some(ast.GetImplementsHeritageClauseElements(class), hasMember)
}
