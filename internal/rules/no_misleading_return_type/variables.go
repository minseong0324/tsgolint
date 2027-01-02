package no_misleading_return_type

import (
	"github.com/microsoft/TypeScript/tsc/shim/ast"
	"github.com/microsoft/TypeScript/tsc/shim/checker"
	"github.com/typescript-eslint/tsgolint/internal/utils"
)

// Subclasses and writes to captured variables can appear after the function.
func (c *analysis) indexFile() {
	if c.writes != nil {
		return
	}
	c.writes = make(map[*ast.Symbol]*ast.Node)
	c.overloads = make(map[*ast.Node][]memberKey)

	var visit func(*ast.Node) bool
	visit = func(node *ast.Node) bool {
		switch node.Kind {
		case ast.KindIdentifier, ast.KindAsExpression, ast.KindTypeAssertionExpression, ast.KindSatisfiesExpression:
			if ast.IsAssignmentTarget(node) {
				c.recordWrite(node)
			}
		case ast.KindMethodDeclaration, ast.KindConstructor:
			if class := node.Parent; node.Body() == nil && ast.IsClassLike(class) && !ast.HasAbstractModifier(node) {
				c.overloads[class] = append(c.overloads[class], c.memberKey(node))
			}
		case ast.KindHeritageClause:
			for _, base := range node.AsHeritageClause().Types.Nodes {
				name := ast.SkipParentheses(ast.GetHeritageClauseElementName(base))
				if !ast.IsIdentifier(name) {
					continue
				}
				if symbol := c.ctx.TypeChecker.GetSymbolAtLocation(name); symbol != nil {
					c.baseClasses.Add(symbol)
				}
			}
		}
		return node.ForEachChild(visit)
	}
	c.ctx.SourceFile.ForEachChild(visit)
}

// A field initializer has its own scope. Its computed name and type use the enclosing scope.
func variableScope(node *ast.Node) *ast.Node {
	for {
		scope := ast.GetThisContainer(node, true, false)
		if ast.IsFunctionLikeDeclaration(scope) || ast.IsClassStaticBlockDeclaration(scope) ||
			ast.IsModuleDeclaration(scope) || ast.IsSourceFile(scope) ||
			(ast.IsInitializedProperty(scope) && ast.IsNodeDescendantOf(node, scope.Initializer())) {
			return scope
		}
		node = scope
	}
}

func (c *analysis) localBinding(id *ast.Node) *ast.Symbol {
	if !ast.IsIdentifier(id) {
		return nil
	}
	s := utils.GetVariableSymbol(c.ctx.TypeChecker, id)
	if s != nil {
		if d := s.ValueDeclaration(); d != nil && ast.IsDeclarationBindingElement(d) && ast.GetSourceFileOfNode(d) == c.ctx.SourceFile {
			return s
		}
	}
	return nil
}

func isDeclarationFlow(flow *ast.FlowNode) bool {
	return flow != nil && flow.Flags&ast.FlowFlagsAssignment != 0 && flow.Node != nil && ast.IsVariableDeclaration(flow.Node)
}

// A write or a branch between the initializer and the return makes the alias ambiguous.
func (c *analysis) returnedValue(ref *ast.Node) *ast.Node {
	for ast.IsIdentifier(ref) {
		d := utils.GetVariableDeclaration(c.localBinding(ref), c.ctx.SourceFile)
		if d == nil {
			return ref
		}
		init := ast.SkipParentheses(d.Initializer())
		if !ast.IsIdentifier(init) && !ast.IsAccessExpression(init) {
			return ref
		}
		f := ref.FlowNodeData().FlowNode
		for f != nil && f.Node != d && (isDeclarationFlow(f) || f.Flags&ast.FlowFlagsCall != 0) {
			f = f.Antecedent
		}
		if f == nil || f.Node != d {
			break
		}
		ref = init
	}
	return ref
}

// A call can change a narrowed property without reassigning its owner.
func (c *analysis) propertyAfterCall(ref *ast.Node, narrowed *checker.Type) *checker.Type {
	if !ast.IsAccessExpression(ref) {
		return nil
	}
	name := ast.GetElementOrPropertyAccessName(ref)
	flow := ref.FlowNodeData().FlowNode
	for isDeclarationFlow(flow) {
		flow = flow.Antecedent
	}
	if name == nil || flow == nil || flow.Flags&ast.FlowFlagsCall == 0 {
		return nil
	}
	tc := c.ctx.TypeChecker
	declared := tc.GetTypeOfPropertyOfType(tc.GetTypeAtLocation(ref.Expression()), name.Text())
	if declared == nil || tc.IsTypeAssignableTo(declared, narrowed) {
		return nil
	}
	return declared
}

func (c *analysis) recordWrite(target *ast.Node) {
	id := ast.SkipOuterExpressions(target, ast.OEKParentheses|ast.OEKAssertions)
	symbol := c.localBinding(id)
	if symbol == nil {
		return
	}
	decl := symbol.ValueDeclaration()
	// A nil scope means another call can change the variable.
	if _, seen := c.writes[symbol]; !seen {
		c.writes[symbol] = variableScope(decl)
	}
	if c.writes[symbol] != variableScope(id) {
		c.writes[symbol] = nil
	}
}

// TypeScript can keep a variable narrowed across a call that changes it
// (microsoft/TypeScript#9998). Only a direct return lets us substitute its declared type.
func (c *analysis) resolveCapturedVariables(node *ast.Node, expressions []typedNode) bool {
	c.indexFile()
	if len(c.writes) == 0 {
		return true
	}
	tc := c.ctx.TypeChecker
	var visit func(*ast.Node) bool
	visit = func(ref *ast.Node) bool {
		if !ast.IsIdentifier(ref) {
			return !(ref.Parent == node && ast.IsComputedPropertyName(ref)) && ref.ForEachChild(visit)
		}
		if ast.IsRightSideOfPropertyAccess(ref) || !ast.IsExpressionNode(ref) && !ast.IsShorthandPropertyAssignment(ref.Parent) {
			return false
		}
		symbol := utils.GetVariableSymbol(tc, ref)
		if scope, written := c.writes[symbol]; !written || scope == variableScope(ref) {
			return false
		}
		declared := tc.GetTypeAtLocation(symbol.ValueDeclaration().Name())
		if tc.GetTypeAtLocation(ref) == declared {
			return false
		}
		// Both traversals visit return expressions in source order.
		for len(expressions) > 0 && expressions[0].node != ref {
			expressions = expressions[1:]
		}
		if len(expressions) == 0 {
			return true
		}
		expressions[0].typ = declared
		return false
	}
	return !node.ForEachChild(visit)
}
