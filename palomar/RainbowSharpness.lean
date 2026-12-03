module

public import RainbowMatching
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace RainbowMatching

private def witness34 (n : ℕ) : Families n := fun i =>
  Finset.univ.filter fun x =>
    if i = 0 then (x 0).val = 0 ∧ (x 1).val ≤ 1
    else if i = 1 then (x 0).val = 0 ∨ ((x 0).val = 1 ∧ (x 1).val ≤ 1)
    else (x 0).val ≤ 1 ∨ (x 1).val ≤ 1

private def witness5 : Families 5 := fun i =>
  Finset.univ.filter fun x =>
    if i = 0 then ((x 0).val = 0 ∧ (x 2).val = 0) ∨
      ((x 0).val ≤ 1 ∧ (x 1).val = 0)
    else if i = 1 then (x 0).val = 0 ∨
      ((x 0).val = 1 ∧ ((x 1).val = 0 ∨ (x 2).val = 0)) ∨
      (2 ≤ (x 0).val ∧ (x 1).val = 0 ∧ (x 2).val = 0)
    else (x 0).val ≤ 1 ∨ (x 1).val = 0

private theorem val_ne_of_rainbow_inj {n : ℕ} {e : Fin 3 → Edge n}
    (h : ∀ j, Function.Injective (fun i => e i j)) {i k : Fin 3} (hik : i ≠ k)
    (j : Fin 3) : (e i j).val ≠ (e k j).val :=
  fun he => hik (h j (Fin.ext he))

private theorem not_rainbow34 (n : ℕ) : ¬ HasRainbow (witness34 n) := by
  rintro ⟨e, hm, hi⟩
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  simp [witness34] at h0 h1 h2
  have h010 := val_ne_of_rainbow_inj hi (i := 0) (k := 1) (by decide) 0
  have h020 := val_ne_of_rainbow_inj hi (i := 0) (k := 2) (by decide) 0
  have h120 := val_ne_of_rainbow_inj hi (i := 1) (k := 2) (by decide) 0
  have h011 := val_ne_of_rainbow_inj hi (i := 0) (k := 1) (by decide) 1
  have h021 := val_ne_of_rainbow_inj hi (i := 0) (k := 2) (by decide) 1
  have h121 := val_ne_of_rainbow_inj hi (i := 1) (k := 2) (by decide) 1
  omega

private theorem not_rainbow5 : ¬ HasRainbow witness5 := by
  rintro ⟨e, hm, hi⟩
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  simp [witness5] at h0 h1 h2
  have h010 := val_ne_of_rainbow_inj hi (i := 0) (k := 1) (by decide) 0
  have h020 := val_ne_of_rainbow_inj hi (i := 0) (k := 2) (by decide) 0
  have h120 := val_ne_of_rainbow_inj hi (i := 1) (k := 2) (by decide) 0
  have h011 := val_ne_of_rainbow_inj hi (i := 0) (k := 1) (by decide) 1
  have h021 := val_ne_of_rainbow_inj hi (i := 0) (k := 2) (by decide) 1
  have h121 := val_ne_of_rainbow_inj hi (i := 1) (k := 2) (by decide) 1
  have h012 := val_ne_of_rainbow_inj hi (i := 0) (k := 1) (by decide) 2
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem offset_predecessor_fails_three : ¬ StrictCutoff 3 (offset 3 - 1) := by
  intro h
  refine not_rainbow34 3 (h (witness34 3) ?_)
  intro i
  fin_cases i <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem offset_predecessor_fails_four : ¬ StrictCutoff 4 (offset 4 - 1) := by
  intro h
  refine not_rainbow34 4 (h (witness34 4) ?_)
  intro i
  fin_cases i <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem offset_predecessor_fails_five : ¬ StrictCutoff 5 (offset 5 - 1) := by
  intro h
  refine not_rainbow5 (h witness5 ?_)
  intro i
  fin_cases i <;> decide

private def box {n : ℕ} (a b c : Finset (Fin n)) : Finset (Edge n) :=
  Fintype.piFinset fun i => if i = 0 then a else if i = 1 then b else c

@[simp] private theorem mem_box {n : ℕ} (a b c : Finset (Fin n)) (x : Edge n) :
    x ∈ box a b c ↔ x 0 ∈ a ∧ x 1 ∈ b ∧ x 2 ∈ c := by
  simp [box, Fintype.mem_piFinset, Fin.forall_fin_succ]

@[simp] private theorem card_box {n : ℕ} (a b c : Finset (Fin n)) :
    (box a b c).card = a.card * b.card * c.card := by
  simp [box, Fintype.card_piFinset, Fin.prod_univ_three, mul_assoc]

section LargeWitness

variable {n : ℕ} [NeZero n]

private def nz : Finset (Fin n) := Finset.univ.erase 0

@[simp] private theorem mem_nz (x : Fin n) : x ∈ nz ↔ x ≠ 0 := by simp [nz]

@[simp] private theorem card_nz : (nz : Finset (Fin n)).card = n - 1 := by
  simp [nz]

/-- Three disjoint axis strata, with the all-zero tuple in the first stratum. -/
private def twoZeros : Finset (Edge n) :=
  box Finset.univ {0} {0} ∪ box {0} nz {0} ∪ box {0} {0} nz

private def oneZero : Finset (Edge n) := Finset.univ \ box nz nz nz

private theorem twoZeros_spec (x : Edge n) :
    x ∈ twoZeros ↔ (x 1 = 0 ∧ x 2 = 0) ∨ (x 0 = 0 ∧ x 2 = 0) ∨
      (x 0 = 0 ∧ x 1 = 0) := by
  simp only [twoZeros, Finset.mem_union, mem_box, Finset.mem_univ, Finset.mem_singleton,
    mem_nz, true_and]
  by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> by_cases h2 : x 2 = 0 <;>
    simp [h0, h1, h2]

private theorem oneZero_spec (x : Edge n) :
    x ∈ oneZero ↔ x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 := by
  by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> simp [oneZero, h0, h1]

private theorem card_twoZeros : (twoZeros : Finset (Edge n)).card = n + (n - 1) + (n - 1) := by
  have h₁ : Disjoint (box Finset.univ {0} {0} : Finset (Edge n)) (box {0} nz {0}) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact ((mem_nz _).mp ((mem_box _ _ _ _).mp hy).2.1)
      (Finset.mem_singleton.mp ((mem_box _ _ _ _).mp hx).2.1)
  have h₂ : Disjoint (box Finset.univ {0} {0} ∪ box {0} nz {0} : Finset (Edge n))
      (box {0} {0} nz) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hz := (mem_nz _).mp ((mem_box _ _ _ _).mp hy).2.2
    rcases Finset.mem_union.mp hx with h | h <;>
      exact hz (Finset.mem_singleton.mp ((mem_box _ _ _ _).mp h).2.2)
  rw [twoZeros, Finset.card_union_of_disjoint h₂, Finset.card_union_of_disjoint h₁]
  simp

private theorem card_oneZero : (oneZero : Finset (Edge n)).card = n^3 - (n - 1)^3 := by
  rw [oneZero, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [pow_succ]

private def largeWitness : Families n :=
  fun i => if i = 0 then twoZeros else oneZero

private theorem not_rainbow_large : ¬ HasRainbow (largeWitness : Families n) := by
  rintro ⟨e, hm, hi⟩
  have h0 : e 0 ∈ twoZeros := by simpa [largeWitness] using hm 0
  have h1 : e 1 ∈ oneZero := by simpa [largeWitness] using hm 1
  have h2 : e 2 ∈ oneZero := by simpa [largeWitness] using hm 2
  rw [twoZeros_spec] at h0
  rw [oneZero_spec] at h1 h2
  have h01 (j : Fin 3) : e 0 j ≠ e 1 j := fun h => (by decide : (0 : Fin 3) ≠ 1) (hi j h)
  have h02 (j : Fin 3) : e 0 j ≠ e 2 j := fun h => (by decide : (0 : Fin 3) ≠ 2) (hi j h)
  have h12 (j : Fin 3) : e 1 j ≠ e 2 j := fun h => (by decide : (1 : Fin 3) ≠ 2) (hi j h)
  rcases h0 with (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    first
    | exact h01 0 (ha.trans h1.symm)
    | exact h01 1 (ha.trans h1.symm)
    | exact h01 1 (hb.trans h1.symm)
    | exact h01 2 (hb.trans h1.symm)
    | exact h02 0 (ha.trans h2.symm)
    | exact h02 1 (ha.trans h2.symm)
    | exact h02 1 (hb.trans h2.symm)
    | exact h02 2 (hb.trans h2.symm)
    | exact h12 0 (h1.trans h2.symm)
    | exact h12 1 (h1.trans h2.symm)
    | exact h12 2 (h1.trans h2.symm)

end LargeWitness

private theorem large_count (n : ℕ) (hn : 6 ≤ n) :
    3*n - 2 + 2*n^2 ≤ n^3 - (n - 1)^3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h₁ : 3 * (6 + m) - 2 = 16 + 3*m := by omega
  have h₂ : 6 + m - 1 = m + 5 := by omega
  rw [h₁, h₂]
  apply Nat.le_sub_of_add_le
  nlinarith [Nat.zero_le (m*m)]

theorem offset_predecessor_fails_large (n : ℕ) (hn : 6 ≤ n) :
    ¬ StrictCutoff n (offset n - 1) := by
  let := NeZero.mk (show n ≠ 0 by omega)
  intro h
  refine not_rainbow_large (h largeWitness ?_)
  have hoff : offset n = 3*n - 2 := by
    simp [offset, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega]
  intro i
  by_cases hi : i = 0
  · subst i
    simp [largeWitness, card_twoZeros, progression, hoff]
    omega
  · have hi' : i.val ≤ 2 := by omega
    have hmul := Nat.mul_le_mul_right (n^2) hi'
    simp [largeWitness, hi, card_oneZero, progression, hoff]
    have hc := large_count n hn
    omega

/-- The immediately preceding strict offset fails for every admissible part size. -/
theorem offset_predecessor_fails (n : ℕ) (hn : 3 ≤ n) :
    ¬ StrictCutoff n (offset n - 1) := by
  by_cases hlarge : 6 ≤ n
  · exact offset_predecessor_fails_large n hlarge
  · have hcases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact offset_predecessor_fails_three
    · exact offset_predecessor_fails_four
    · exact offset_predecessor_fails_five

theorem offset_le_of_strictCutoff {n c : ℕ} (hn : 3 ≤ n) (hc : StrictCutoff n c) :
    offset n ≤ c := by
  by_contra h
  apply offset_predecessor_fails n hn
  intro F hm
  apply hc F
  intro i
  have hi : progression n c i ≤ progression n (offset n - 1) i := by
    simp only [progression]
    omega
  exact hi.trans_lt (hm i)

#print axioms offset_predecessor_fails
#print axioms offset_le_of_strictCutoff

end RainbowMatching
