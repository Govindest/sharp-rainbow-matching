module

public import ExpandedThresholds
public import ThresholdArithmetic
public import WeightPolynomial
public import LargeLowerBounds

@[expose] public section

namespace RainbowParametric

private theorem three_four_counts (j : Fin 5) :
    coefficients (Finset.univ : Finset (Edge 4 3)) j =
      ![16, 32, 24, 8, 1] j := by
  revert j
  decide +kernel

private theorem three_four_weight (D : Finset (Edge 4 3)) (n : ℕ) (hn : 2 ≤ n) :
    (weightedTrace n D : ℤ) =
      (coefficients D 0 : ℤ) + (coefficients D 1 : ℤ) * ((n : ℤ)-2) +
      (coefficients D 2 : ℤ) * ((n : ℤ)-2)^2 +
      (coefficients D 3 : ℤ) * ((n : ℤ)-2)^3 +
      (coefficients D 4 : ℤ) * ((n : ℤ)-2)^4 := by
  rw [weightedTrace_eq_polynomial]
  norm_num [Fin.sum_univ_succ, Nat.cast_sub hn] <;> ring

private theorem three_four_raw (i : Fin 3) (n : ℕ) (hn : 6 ≤ n) (w : ℕ) :
    offsetThreeFour n + i.val * n^3 < w ↔
      (i.val : ℤ) * (n : ℤ)^3 + 3 * (n : ℤ)^2 - n ≤ (w : ℤ) := by
  have h : n+1 ≤ 3*n^2 := by nlinarith
  rw [offsetThreeFour, if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
    if_neg (show n ≠ 5 by omega), Nat.sub_sub, ← Nat.succ_le_iff]
  change 3*n^2-(n+1)+i.val*n^3+1 ≤ w ↔ _
  rw [← Int.ofNat_le]
  push_cast [Nat.cast_sub h]
  constructor <;> intro hh <;> linarith

/-- The n = 38 trace exclusion, once certified, suffices for every larger n. -/
theorem three_four_exclusion_of_38 (h38 : TraceExclusion 2 4 38 (offsetThreeFour 38))
    (n : ℕ) (hn : 38 ≤ n) : TraceExclusion 2 4 n (offsetThreeFour n) := by
  intro D hd hw
  apply h38 D hd
  intro i
  have source : (i.val : ℤ) * (n : ℤ)^3 + 3 * (n : ℤ)^2 - n ≤
      (weightedTrace n (D i) : ℤ) := (three_four_raw i n (by omega) _).mp (hw i)
  rw [three_four_weight (D i) n (by omega)] at source
  apply (three_four_raw i 38 (by decide) _).mpr
  rw [three_four_weight (D i) 38 (by decide)]
  have bound (j : Fin 5) : (coefficients (D i) j : ℤ) ≤ (![(16 : ℤ),32,24,8,1] j) := by
    have h := coefficients_le_univ (D i) j
    rw [three_four_counts] at h
    fin_cases j <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ] at h ⊢ <;> exact_mod_cast h
  have hi : (i.val : ℤ) ≤ 2 := by have := i.isLt; omega
  have hx : (36 : ℤ) ≤ (n : ℤ)-2 := by omega
  have hc := three_four_cutoff_stable (i.val : ℤ) (coefficients (D i) 0)
    (coefficients (D i) 1) (coefficients (D i) 2) (coefficients (D i) 3)
    (coefficients (D i) 4) ((n : ℤ)-2) (by positivity) hi
    (by positivity) (bound 0) (by positivity) (bound 1) (by positivity) (bound 2)
    (by positivity) (bound 3) (by positivity) (bound 4) hx
  have hc' := hc.mp (by convert source using 1 <;> ring)
  norm_num at hc' ⊢
  exact hc'

/-- This isolates the single finite certificate needed for all sizes n ≥ 38. -/
theorem three_four_exact_of_38 (h38 : TraceExclusion 2 4 38 (offsetThreeFour 38))
    (n : ℕ) (hn : 38 ≤ n) : IsLeast {c : ℕ | StrictCutoff 3 4 n c} (offsetThreeFour n) :=
  exact_of_traceExclusion (by omega) (three_four_exclusion_of_38 h38 n hn)
    (threeFour_lower_large n (by omega))

end RainbowParametric

#print axioms RainbowParametric.three_four_exact_of_38
