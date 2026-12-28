package engine

import (
	"math"
	"testing"
)

func TestResetSetBasicAndAutoGrow(t *testing.T) {
	// Zero value must be directly usable.
	var rs ResetSet
	if rs.Contains(0) || rs.Contains(-1) {
		t.Fatalf("empty ResetSet reported membership")
	}

	rs.Add(3)
	rs.Add(0)
	rs.Add(-1) // ignored safely
	if !rs.Contains(0) || !rs.Contains(3) || rs.Contains(1) || rs.Contains(2) {
		t.Fatalf("unexpected membership after Add")
	}

	rs.Clear()
	if rs.Contains(0) || rs.Contains(3) {
		t.Fatalf("Clear did not empty ResetSet")
	}

	rs.Expand()
	rs.EnsureCapacity(20)
	rs.Add(19)
	if !rs.Contains(19) || rs.Contains(18) {
		t.Fatalf("EnsureCapacity/Add failed at index 19")
	}
}

func TestResetSetGenerationOverflow(t *testing.T) {
	rs := NewResetSet(8)
	rs.Add(2)
	rs.Add(5)

	// Force uint16 generation wrap-around past 65535.
	for i := 0; i < math.MaxUint16+5; i++ {
		rs.Clear()
		if rs.Contains(2) || rs.Contains(5) {
			t.Fatalf("stale membership resurfaced after %d clears", i+1)
		}
		if i%1000 == 0 {
			rs.Add(2)
			if !rs.Contains(2) {
				t.Fatalf("Add failed on iteration %d", i)
			}
		}
	}
}

func TestEMA(t *testing.T) {
	ema := NewEMA(0.5)
	if ema.Val() != 0 {
		t.Fatalf("initial Val() = %v, want 0", ema.Val())
	}

	ema.Add(10)
	if ema.Val() != 10 {
		t.Fatalf("first sample Val() = %v, want 10", ema.Val())
	}

	ema.Add(20)
	if math.Abs(ema.Val()-15) > 1e-12 {
		t.Fatalf("second sample Val() = %v, want 15", ema.Val())
	}

	ema.Add(30)
	if math.Abs(ema.Val()-22.5) > 1e-12 {
		t.Fatalf("third sample Val() = %v, want 22.5", ema.Val())
	}
}
