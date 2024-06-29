package fzn

import (
	"fmt"

	"github.com/rhartert/gofzn/fzn"
)

func exprToIdentifier(expr fzn.Expr) (string, error) {
	if expr.Expr == nil {
		return "", fmt.Errorf("nit literal expression")
	}
	if expr.Expr.Identifier == "" {
		return "", fmt.Errorf("missing identifier")
	}
	return expr.Expr.Identifier, nil
}

func exprToInt(expr fzn.Expr) (int, error) {
	if expr.Expr == nil {
		return 0, fmt.Errorf("nit literal expression")
	}
	if expr.Expr.Literal.Int == nil {
		return 0, fmt.Errorf("missing int")
	}
	return *expr.Expr.Literal.Int, nil
}

func exprTosliceIdentifers(expr fzn.Expr) ([]string, error) {
	if expr.Expr != nil {
		return nil, fmt.Errorf("not an array")
	}
	return basicExprToSliceIndentifiers(expr.Exprs)
}

func basicExprToSliceIndentifiers(exprs []fzn.BasicExpr) ([]string, error) {
	s := make([]string, len(exprs))
	for _, e := range exprs {
		if e.Identifier == "" {
			return nil, fmt.Errorf("not an identifier")
		}
		s = append(s, e.Identifier)
	}
	return s, nil
}

func exprTosliceInt(expr fzn.Expr) ([]int, error) {
	if expr.Expr != nil {
		return nil, fmt.Errorf("not an array")
	}
	s := make([]int, len(expr.Exprs))
	for _, e := range expr.Exprs {
		if e.Literal.Int == nil {
			return nil, fmt.Errorf("not an int")
		}
		s = append(s, *e.Literal.Int)
	}
	return s, nil
}

func exprToSliceBool(expr fzn.Expr) ([]bool, error) {
	if expr.Expr != nil {
		return nil, fmt.Errorf("not an array")
	}
	s := make([]bool, len(expr.Exprs))
	for _, e := range expr.Exprs {
		if e.Literal.Int == nil {
			return nil, fmt.Errorf("not a bool")
		}
		s = append(s, *e.Literal.Bool)
	}
	return s, nil
}

func exprTosliceFloat(expr fzn.Expr) ([]float64, error) {
	if expr.Expr != nil {
		return nil, fmt.Errorf("not an array")
	}
	s := make([]float64, len(expr.Exprs))
	for _, e := range expr.Exprs {
		if e.Literal.Float == nil {
			return nil, fmt.Errorf("not a float")
		}
		s = append(s, *e.Literal.Float)
	}
	return s, nil
}
