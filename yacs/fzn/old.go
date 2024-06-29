package fzn

// switch vd.Variable.Type {
// case fzn.VarTypeBool:

// 	if vd.Array == nil {
// 		x := h.solver.VarBool()
// 		h.boolVars[vd.Identifier] = x
// 	}

// 	size := vd.Array.End - vd.Array.Start + 1
// 	array := make([]core.VarBool, size)
// 	for i := range array {
// 		array[i] = h.solver.VarBool()
// 	}
// 	h.boolVarArrays[vd.Identifier] = array
// 	return nil

// case fzn.VarTypeIntRange:

// 	min := core.MinInt
// 	max := core.MaxInt

// 	if d := vd.Variable.IntDomain; d != nil {
// 		if len(d.Values) != 1 {
// 			return fmt.Errorf("domain should be a single range")
// 		}
// 		if m := d.Values[0][0]; m < min {
// 			return fmt.Errorf("minimum int is %d, got %d", core.MinInt, m)
// 		} else {
// 			min = m
// 		}
// 		if m := d.Values[0][0]; m > max {
// 			return fmt.Errorf("maximum int is %d, got %d", core.MaxInt, m)
// 		} else {
// 			max = m
// 		}
// 	}

// 	if vd.Array == nil {
// 		x := h.solver.VarIntRange(min, max)
// 		h.intRangeVars[vd.Identifier] = x
// 		return nil
// 	}

// 	size := vd.Array.End - vd.Array.Start + 1
// 	array := make([]core.VarIntRange, size)
// 	for i := range array {
// 		array[i] = h.solver.VarIntRange(min, max)
// 	}
// 	h.intRangeVarArrays[vd.Identifier] = array
// 	return nil

// case fzn.VarTypeIntSet:

// 	if len(vd.Variable.IntDomain.Values) == 0 {
// 		return fmt.Errorf("set of int should have a domain")
// 	}

// 	h.intBuffer = h.intBuffer[:0] // reset
// 	for _, r := range vd.Variable.IntDomain.Values {
// 		if r[1] < r[0] {
// 			return fmt.Errorf("inconsistent domain")
// 		}
// 		for v := r[0]; v <= r[1]; v++ {
// 			h.intBuffer = append(h.intBuffer, v)
// 		}
// 	}

// 	slices.Sort(h.intBuffer)
// 	domain := slices.Compact(h.intBuffer)
// 	if len(domain) != len(h.intBuffer) {
// 		return fmt.Errorf("duplicate values in domain")
// 	}

// 	if vd.Array == nil {
// 		x := h.solver.VarIntSetFromValues(domain)
// 		h.intSetVars[vd.Identifier] = x
// 		return nil
// 	}

// 	size := vd.Array.End - vd.Array.Start + 1
// 	array := make([]core.VarIntSet, size)
// 	for i := range array {
// 		array[i] = h.solver.VarIntSetFromValues(domain)
// 	}
// 	h.intSetVarArrays[vd.Identifier] = array
// 	return nil

// case fzn.VarTypeFloatRange:
// 	fallthrough
// default:
// 	return fmt.Errorf("variable type %q is not supported", vd.Variable.Type)
// }
