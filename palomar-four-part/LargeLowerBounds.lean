module

public import WeightPolynomial
public import ExpandedThresholds

@[expose] public section

namespace RainbowParametric

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def threeFour_large_words : Fin 3 → ℕ :=
  ![0x10093c020127804924f, 0x492793c924f2793c9fff, 0x4f27ffc9e4fff93c9fff]

def fourThree_large_words : Fin 4 → ℕ :=
  ![0x300030013333f, 0x11331133333f33ff, 0x333f333f333fffff, 0x333f333f333fffff]

private theorem threeFour_large_coefficients :
    ∀ (i : Fin 3) (j : Fin 5),
      coefficients (traceSystem (k := 4) threeFour_large_words i) j =
        (![( ![9,11,3,0,0] : Fin 5 → ℕ), ![13,21,10,1,0], ![14,25,15,3,0]] :
          Fin 3 → Fin 5 → ℕ) i j := by
  decide +kernel

private theorem fourThree_large_coefficients :
    ∀ (i : Fin 4) (j : Fin 4),
      coefficients (traceSystem (k := 3) fourThree_large_words i) j =
        (![( ![12,5,0,0] : Fin 4 → ℕ), ![20,13,1,0], ![23,19,4,0], ![23,19,4,0]] :
          Fin 4 → Fin 4 → ℕ) i j := by
  decide +kernel

private theorem sub_add_le {x y u v : ℕ} (hy : y ≤ x) (h : x + u ≤ v + y) :
    x - y + u ≤ v := by omega

/-- The explicit large four-part witness, with size counts checked by Lean. -/
theorem threeFour_lower_large (n : ℕ) (hn : 6 ≤ n) :
    ∃ F : Families 3 4 n, ¬ Rainbow F ∧
      ∀ i, offsetThreeFour n + i.val * n^3 ≤ (F i).card := by
  apply obstruction_of_mask (last := 2) (parts := 4) (by omega) threeFour_large_words
  · unfold Downset
    decide +kernel
  · decide +kernel
  · intro i
    rw [weightedTrace_eq_polynomial]
    simp only [threeFour_large_coefficients, offsetThreeFour,
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 5 by omega)]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 6 + r - 2 = r + 4 by omega]
    rw [Nat.sub_sub]
    apply sub_add_le (by nlinarith)
    fin_cases i <;> norm_num [Fin.sum_univ_succ] <;>
      nlinarith [Nat.zero_le r, Nat.zero_le (r^2), Nat.zero_le (r^3)]

/-- The explicit large three-part witness, with size counts checked by Lean. -/
theorem fourThree_lower_large (n : ℕ) (hn : 10 ≤ n) :
    ∃ F : Families 4 3 n, ¬ Rainbow F ∧
      ∀ i, offsetFourThree n + i.val * n^2 ≤ (F i).card := by
  apply obstruction_of_mask (last := 3) (parts := 3) (by omega) fourThree_large_words
  · unfold Downset
    decide +kernel
  · decide +kernel
  · intro i
    rw [weightedTrace_eq_polynomial]
    simp only [fourThree_large_coefficients, offsetFourThree,
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega),
      if_neg (show n ≠ 8 by omega), if_neg (show n ≠ 9 by omega)]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 10 + r - 3 = r + 7 by omega]
    apply sub_add_le (by nlinarith)
    fin_cases i <;> norm_num [Fin.sum_univ_succ] <;>
      nlinarith [Nat.zero_le r, Nat.zero_le (r^2)]

end RainbowParametric

#print axioms RainbowParametric.threeFour_lower_large
#print axioms RainbowParametric.fourThree_lower_large
