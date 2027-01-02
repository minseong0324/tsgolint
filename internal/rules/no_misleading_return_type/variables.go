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

func unwrap(node *ast.Node) *ast.Node {
	return ast.SkipOuterExpressions(node, ast.OEKAll)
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

// Calls can invalidate a narrowed property without reassigning its owner.
func (c *analysis) propertyAfterCalls(ref *ast.Node, narrowed *checker.Type) *checker.Type {
	if !ast.IsAccessExpression(ref) {
		return nil
	}
	name := ast.GetElementOrPropertyAccessName(ref)
	if name == nil {
		return nil
	}
	tc := c.ctx.TypeChecker
	for flow := ref.FlowNodeData().FlowNode; flow != nil; flow = flow.Antecedent {
		if isDeclarationFlow(flow) {
			continue
		}
		if flow.Flags&ast.FlowFlagsCall == 0 {
			break
		}
		declared := tc.GetTypeOfPropertyOfType(tc.GetTypeAtLocation(ref.Expression()), name.Text())
		if declared == nil || tc.IsTypeAssignableTo(declared, narrowed) {
			break
		}
		if sig := tc.GetResolvedSignature(flow.Node); sig == nil || c.mayChangeProperty(sig.Declaration(), ref, narrowed) {
			return declared
		}
	}
	return nil
}

func (c *analysis) mayChangeProperty(fn, ref *ast.Node, narrowed *checker.Type) bool {
	if c.isReadOnlyCall(fn) {
		return false
	}
	body := functionExpression(fn)
	if body == nil || !ast.IsAssignmentExpression(body, true) || !ast.IsAccessExpression(body.AsBinaryExpression().Left) {
		return true
	}
	write := body.AsBinaryExpression()
	tc := c.ctx.TypeChecker
	if ast.IsPrimitiveLiteralValue(write.Right, true) && tc.IsTypeAssignableTo(tc.GetTypeAtLocation(write.Right), narrowed) {
		return false
	}
	left := utils.GetConstantVariableInitializer(tc, unwrap(write.Left.Expression()))
	right := utils.GetConstantVariableInitializer(tc, unwrap(ref.Expression()))
	return left == nil || right == nil || !ast.IsObjectLiteralExpression(unwrap(left)) || !ast.IsObjectLiteralExpression(unwrap(right)) || left == right
}

// A call signature alone cannot exclude writes through this or arguments.
func (c *analysis) isReadOnlyCall(decl *ast.Node) bool {
	if !ast.IsFunctionLikeDeclaration(decl) || decl.Body() == nil {
		return decl != nil && decl.Kind == ast.KindMethodSignature && ast.IsInterfaceDeclaration(decl.Parent) &&
			decl.Parent.Name().Text() == "Object" && utils.IsSourceFileDefaultLibrary(c.ctx.Program, ast.GetSourceFileOfNode(decl))
	}
	if !utils.Every(decl.Parameters(), func(p *ast.Node) bool { return ast.IsIdentifier(p.Name()) && p.Initializer() == nil }) {
		return false
	}
	body := decl.Body()
	expr := functionExpression(decl)
	return ast.IsBlock(body) && len(body.Statements()) == 0 || expr != nil && ast.IsDottedName(expr)
}

// The only expression a function evaluates, if its body has a single statement.
func functionExpression(fn *ast.Node) *ast.Node {
	if !ast.IsFunctionLikeDeclaration(fn) || fn.Body() == nil {
		return nil
	}
	body := fn.Body()
	if !ast.IsBlock(body) {
		return unwrap(body)
	}
	stmts := body.Statements()
	if len(stmts) != 1 {
		return nil
	}
	if stmt := stmts[0]; (ast.IsReturnStatement(stmt) || ast.IsExpressionStatement(stmt)) && stmt.Expression() != nil {
		return unwrap(stmt.Expression())
	}
	return nil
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
