module

public import RainbowMatching
public import FlagshipFinite
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace RainbowMatching

open FlagshipFinite

/-- Trace edges are indexed in base three, with coordinate zero most significant. -/
def edgeIndex (x : Edge 3) : Fin 27 :=
  ⟨9 * (x 0).val + 3 * (x 1).val + (x 2).val, by
    have h₀ := (x 0).isLt
    have h₁ := (x 1).isLt
    have h₂ := (x 2).isLt
    omega⟩

/-- Decode the three base-three digits of an index. -/
def decodeEdge (i : ℕ) : Edge 3 := fun j =>
  ⟨(if j = 0 then i / 9 else if j = 1 then i / 3 else i) % 3, by omega⟩

@[simp] theorem decodeEdge_edgeIndex (x : Edge 3) : decodeEdge (edgeIndex x).val = x := by
  funext j
  apply Fin.ext
  have h₀ := (x 0).isLt
  have h₁ := (x 1).isLt
  have h₂ := (x 2).isLt
  fin_cases j <;> simp [decodeEdge, edgeIndex] <;> omega

@[simp] theorem edgeIndex_decodeEdge (i : Fin 27) : edgeIndex (decodeEdge i.val) = i := by
  fin_cases i <;> decide

def edgeIndexEquiv : Edge 3 ≃ Fin 27 where
  toFun := edgeIndex
  invFun i := decodeEdge i.val
  left_inv := decodeEdge_edgeIndex
  right_inv := edgeIndex_decodeEdge

/-- A trace edge's bit is set precisely when it belongs to the finite family. -/
def traceMask (D : Finset (Edge 3)) : Mask :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 27 => decide (decodeEdge i.val ∈ D))).cast
    List.length_ofFn

theorem selected_traceMask_decode (D : Finset (Edge 3)) {i : ℕ} (hi : i < 27) :
    selected (traceMask D) i = decide (decodeEdge i ∈ D) := by
  simp only [selected, traceMask, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi, Option.getD_some]

@[simp] theorem selected_traceMask (D : Finset (Edge 3)) (x : Edge 3) :
    selected (traceMask D) (edgeIndex x).val = decide (x ∈ D) := by
  rw [selected_traceMask_decode D (edgeIndex x).isLt, decodeEdge_edgeIndex]

private theorem predecessors_sound (i j : ℕ) (h : (i,j) ∈ predecessors) :
    i < 27 ∧ j < 27 ∧ ∀ k : Fin 3, decodeEdge j k ≤ decodeEdge i k := by
  have check : predecessors.all
      (fun p => decide (p.1 < 27 ∧ p.2 < 27 ∧
        ∀ k : Fin 3, decodeEdge p.2 k ≤ decodeEdge p.1 k)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp check _ h)

theorem respects_traceMask {D : Finset (Edge 3)} (hd : Downset D) :
    respects (traceMask D) predecessors = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ hij
  obtain ⟨hi, hj, hle⟩ := predecessors_sound i j hij
  simp only [selected_traceMask_decode D hi, selected_traceMask_decode D hj]
  by_cases hm : decodeEdge i ∈ D
  · simp [hm, hd hm hle]
  · simp [hm]

theorem mem_of_subset_traceMask {D : Finset (Edge 3)} {f : Mask}
    (h : subset f (traceMask D) = true) {i : ℕ} (hi : i < 27)
    (hf : selected f i = true) : decodeEdge i ∈ D := by
  have hm := FlagshipFinite.subset_selected h hf
  rw [selected_traceMask_decode D hi] at hm
  exact of_decide_eq_true hm

private theorem decode_ne_of_separate {i j : ℕ} (hi : i < 27) (hj : j < 27)
    (hs : separate i j = true) (k : Fin 3) : decodeEdge i k ≠ decodeEdge j k := by
  simp [separate, Bool.and_eq_true, and_assoc] at hs
  intro he
  have he' := congrArg Fin.val he
  fin_cases k <;> simp [decodeEdge] at he' <;> omega

/-- A legal triple hit by the masks gives actual trace representatives. -/
theorem rainbow_of_legal_hit {D : Families 3} {p : Triple}
    (hl : legal p = true)
    (hh : hit (traceMask (D 0)) (traceMask (D 1)) (traceMask (D 2)) p = true) :
    Rainbow D := by
  rcases p with ⟨a,b,c⟩
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hl
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := hl
  simp only [hit, Bool.and_eq_true, and_assoc] at hh
  have ha' : decodeEdge a ∈ D 0 := by
    exact of_decide_eq_true (by simpa only [selected_traceMask_decode _ ha] using hh.1)
  have hb' : decodeEdge b ∈ D 1 := by
    exact of_decide_eq_true (by simpa only [selected_traceMask_decode _ hb] using hh.2.1)
  have hc' : decodeEdge c ∈ D 2 := by
    exact of_decide_eq_true (by simpa only [selected_traceMask_decode _ hc] using hh.2.2)
  let e : Fin 3 → Edge 3 := fun i =>
    if i = 0 then decodeEdge a else if i = 1 then decodeEdge b else decodeEdge c
  refine ⟨e, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [e, ha', hb', hc']
  · intro j i k he
    have hnAB := decode_ne_of_separate ha hb hab j
    have hnAC := decode_ne_of_separate ha hc hac j
    have hnBC := decode_ne_of_separate hb hc hbc j
    fin_cases i <;> fin_cases k <;>
      first
      | rfl
      | exact (hnAB (by simpa [e] using he)).elim
      | exact (hnAC (by simpa [e] using he)).elim
      | exact (hnBC (by simpa [e] using he)).elim
      | exact (hnAB (by simpa [e] using he.symm)).elim
      | exact (hnAC (by simpa [e] using he.symm)).elim
      | exact (hnBC (by simpa [e] using he.symm)).elim

set_option maxHeartbeats 1500000 in
open scoped BigOperators in
theorem sum_traceMask (D : Finset (Edge 3)) (F : Edge 3 → ℕ) :
    (∑ i : Fin 27, if selected (traceMask D) i.val then F (decodeEdge i.val) else 0) =
      ∑ x ∈ D, F x := by
  calc
    _ = ∑ i : Fin 27, if decodeEdge i.val ∈ D then F (decodeEdge i.val) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp [selected_traceMask_decode D i.isLt]
    _ = ∑ x : Edge 3, if x ∈ D then F x else 0 := by
      exact edgeIndexEquiv.symm.sum_comp (fun x : Edge 3 => if x ∈ D then F x else 0)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

#print axioms respects_traceMask
#print axioms mem_of_subset_traceMask
#print axioms rainbow_of_legal_hit
#print axioms sum_traceMask

end RainbowMatching
