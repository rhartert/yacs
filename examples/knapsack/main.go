// Command knapsack solves 0-1 knapsack instances to proved optimality using
// YACS's explained linear constraints and branch-and-bound maximization.
package main

import (
	"bufio"
	"bytes"
	"cmp"
	"flag"
	"fmt"
	"math"
	"os"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/rhartert/yacs"
)

type knapsackInstance struct {
	Capacity int32
	Values   []int32
	Weights  []int32
	Scale    int64
}

func main() {
	useCPIP := flag.Bool("cpip", true, "enable CPIP conflict analysis")
	timeout := flag.Duration("timeout", 0, "optional solve timeout (e.g. 10s)")
	flag.Parse()

	if flag.NArg() != 1 {
		fmt.Fprintf(os.Stderr, "usage: knapsack [flags] <instance-file>\n")
		os.Exit(2)
	}

	inst, err := parseInstance(flag.Arg(0))
	if err != nil {
		fmt.Fprintf(os.Stderr, "knapsack: failed to parse %s: %v\n", flag.Arg(0), err)
		os.Exit(1)
	}

	solver, items, obj, err := buildModel(inst, *useCPIP, *timeout)
	if err != nil {
		fmt.Fprintf(os.Stderr, "knapsack: model error: %v\n", err)
		os.Exit(1)
	}

	start := time.Now()
	status := solver.Maximize(obj, nil)
	elapsed := time.Since(start)
	stats := solver.Statistics()

	if status == yacs.Unsatisfiable || stats.Solutions == 0 {
		fmt.Printf("status=%s conflicts=%d decisions=%d elapsed=%s\n",
			status, stats.Conflicts, stats.Decisions, elapsed)
		return
	}

	sol := solver.Solution()
	gotVal, gotWeight, err := verifySolution(inst, sol, items, obj)
	if err != nil {
		fmt.Fprintf(os.Stderr, "knapsack: invalid solution: %v\n", err)
		os.Exit(1)
	}

	fmt.Printf("status=%s optimal=%s weight=%s/%s conflicts=%d decisions=%d propagations=%d elapsed=%s\n",
		status,
		formatScaled(gotVal, inst.Scale),
		formatScaled(gotWeight, inst.Scale),
		formatScaled(int64(inst.Capacity), inst.Scale),
		stats.Conflicts, stats.Decisions, stats.Propagations, elapsed)
}

func buildModel(inst *knapsackInstance, useCPIP bool, timeout time.Duration) (*yacs.Solver, []yacs.BoolVar, yacs.IntVar, error) {
	opts := yacs.DefaultOptions
	opts.UseCPIP = useCPIP
	if timeout > 0 {
		opts.Timeout = timeout
	}

	s := yacs.NewSolver(opts)
	n := len(inst.Values)
	items := make([]yacs.BoolVar, n)
	weightTerms := make([]yacs.IntVar, n)
	valueTerms := make([]yacs.IntVar, 0, n+1)

	var totalValue int64
	for i := range n {
		items[i] = s.NewBoolVar()
		weightTerms[i] = items[i].IntVar().ScaleBy(inst.Weights[i])
		valueTerms = append(valueTerms, items[i].IntVar().ScaleBy(inst.Values[i]))
		totalValue += int64(inst.Values[i])
	}
	if totalValue > math.MaxInt32-1 {
		return nil, nil, yacs.IntVar{}, fmt.Errorf("total scaled value %d exceeds int32 domain limit", totalValue)
	}

	obj := s.NewIntVar(0, int32(totalValue))
	valueTerms = append(valueTerms, obj.Negate())

	if err := s.AddLinearLE(weightTerms, inst.Capacity); err != nil {
		return nil, nil, yacs.IntVar{}, err
	}
	if err := s.AddLinearEQ(valueTerms, 0); err != nil {
		return nil, nil, yacs.IntVar{}, err
	}

	// Dominance / symmetry-breaking cuts: if item a has >= value and <= weight
	// than item b (breaking ties by index), an optimal packing never needs b without a.
	for a := range n {
		for b := range n {
			if a == b {
				continue
			}
			better := inst.Values[a] >= inst.Values[b] && inst.Weights[a] <= inst.Weights[b]
			tie := inst.Values[a] == inst.Values[b] && inst.Weights[a] == inst.Weights[b]
			if better && (!tie || a < b) {
				s.AddNogood(items[b].True(), items[a].False())
			}
		}
	}

	// Branch only on item decisions ordered by descending value/weight ratio,
	// using negated views so branching on v <= lb(v) tries including high-density
	// items first without ever splitting the wide objective domain directly.
	order := make([]int, n)
	for i := range n {
		order[i] = i
	}
	slices.SortStableFunc(order, func(a, b int) int {
		// Compare values[a]/weights[a] > values[b]/weights[b] via cross-multiplication.
		lhs := int64(inst.Values[a]) * int64(inst.Weights[b])
		rhs := int64(inst.Values[b]) * int64(inst.Weights[a])
		if lhs != rhs {
			return cmp.Compare(rhs, lhs)
		}
		return cmp.Compare(inst.Values[b], inst.Values[a])
	})
	decisionVars := make([]yacs.IntVar, n)
	for i, idx := range order {
		decisionVars[i] = items[idx].IntVar().Negate()
	}
	s.SetBrancher(yacs.NewLexicographicBrancher(decisionVars))
	return s, items, obj, nil
}

func verifySolution(inst *knapsackInstance, sol yacs.Solution, items []yacs.BoolVar, obj yacs.IntVar) (int64, int64, error) {
	var totalVal, totalWeight int64
	for i, b := range items {
		if sol.BoolValue(b) {
			totalVal += int64(inst.Values[i])
			totalWeight += int64(inst.Weights[i])
		}
	}
	if totalWeight > int64(inst.Capacity) {
		return 0, 0, fmt.Errorf("weight %d exceeds capacity %d", totalWeight, inst.Capacity)
	}
	if objVal := int64(sol.Value(obj)); objVal != totalVal {
		return 0, 0, fmt.Errorf("objective %d != sum of selected values %d", objVal, totalVal)
	}
	return totalVal, totalWeight, nil
}

// parseInstance reads a 0-1 knapsack file ("<n> <capacity>" followed by n lines
// of "<value> <weight>"). Decimal numbers (such as f5_l-d_kp_15_375) are scaled
// uniformly by the minimal power of 10 that makes all values exact integers.
func parseInstance(path string) (*knapsackInstance, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}

	var rawLines [][]string
	scanner := bufio.NewScanner(bytes.NewReader(data))
	for scanner.Scan() {
		fields := strings.Fields(scanner.Text())
		if len(fields) == 0 {
			continue
		}
		rawLines = append(rawLines, fields)
	}
	if err := scanner.Err(); err != nil {
		return nil, err
	}
	if len(rawLines) < 1 || len(rawLines[0]) < 2 {
		return nil, fmt.Errorf("missing header '<n> <capacity>'")
	}

	n, err := strconv.Atoi(rawLines[0][0])
	if err != nil || n < 0 {
		return nil, fmt.Errorf("invalid item count %q", rawLines[0][0])
	}
	if len(rawLines) < n+1 {
		return nil, fmt.Errorf("expected %d item lines, found %d", n, len(rawLines)-1)
	}

	maxFrac := fracDigits(rawLines[0][1])
	for i := 1; i <= n; i++ {
		if len(rawLines[i]) < 2 {
			return nil, fmt.Errorf("item line %d: expected '<value> <weight>'", i)
		}
		maxFrac = max(maxFrac, fracDigits(rawLines[i][0]), fracDigits(rawLines[i][1]))
	}

	if maxFrac > 9 {
		return nil, fmt.Errorf("fractional precision %d exceeds supported maximum of 9 decimals", maxFrac)
	}
	scale := pow10(maxFrac)
	capVal, err := parseScaledInt32(rawLines[0][1], maxFrac)
	if err != nil {
		return nil, fmt.Errorf("capacity %q: %w", rawLines[0][1], err)
	}

	values := make([]int32, n)
	weights := make([]int32, n)
	for i := range n {
		v, err := parseScaledInt32(rawLines[i+1][0], maxFrac)
		if err != nil {
			return nil, fmt.Errorf("item %d value %q: %w", i, rawLines[i+1][0], err)
		}
		w, err := parseScaledInt32(rawLines[i+1][1], maxFrac)
		if err != nil {
			return nil, fmt.Errorf("item %d weight %q: %w", i, rawLines[i+1][1], err)
		}
		values[i] = v
		weights[i] = w
	}

	return &knapsackInstance{
		Capacity: capVal,
		Values:   values,
		Weights:  weights,
		Scale:    scale,
	}, nil
}

func fracDigits(s string) int {
	dot := strings.IndexByte(s, '.')
	if dot < 0 {
		return 0
	}
	frac := strings.TrimRight(s[dot+1:], "0")
	return len(frac)
}

func parseScaledInt32(s string, decimals int) (int32, error) {
	if decimals < 0 || decimals > 9 {
		return 0, fmt.Errorf("decimal precision %d out of supported range [0, 9]", decimals)
	}
	if strings.HasPrefix(s, "-") {
		return 0, fmt.Errorf("negative value %q not supported", s)
	}

	intPart, fracPart, hasDot := strings.Cut(s, ".")
	whole, err := strconv.ParseInt(intPart, 10, 64)
	if err != nil {
		return 0, err
	}

	var frac int64
	if hasDot {
		fracPart = strings.TrimRight(fracPart, "0")
		if len(fracPart) > decimals {
			return 0, fmt.Errorf("precision exceeds %d decimals", decimals)
		}
		for i := range len(fracPart) {
			if fracPart[i] < '0' || fracPart[i] > '9' {
				return 0, fmt.Errorf("invalid fractional digits %q", fracPart)
			}
		}
		if len(fracPart) > 0 {
			padded := fracPart + strings.Repeat("0", decimals-len(fracPart))
			frac, err = strconv.ParseInt(padded, 10, 64)
			if err != nil {
				return 0, err
			}
		}
	}

	factor := pow10(decimals)
	if whole < 0 || whole > (math.MaxInt32-1)/factor {
		return 0, fmt.Errorf("scaled value %q out of int32 range", s)
	}
	scaled := whole*factor + frac
	if scaled < 0 || scaled > math.MaxInt32-1 {
		return 0, fmt.Errorf("scaled value %d out of int32 range", scaled)
	}
	return int32(scaled), nil
}

func pow10(exp int) int64 {
	res := int64(1)
	for range exp {
		res *= 10
	}
	return res
}

func formatScaled(val, scale int64) string {
	if scale <= 1 {
		return strconv.FormatInt(val, 10)
	}
	return fmt.Sprintf("%.4f", float64(val)/float64(scale))
}
