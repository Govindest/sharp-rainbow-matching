module

public import RainbowSharpness
public import RainbowMaskBridge
public import MaskWeights

@[expose] public section

namespace RainbowMatching

open FlagshipFinite
open scoped BigOperators

private theorem trace_value (D : Finset (Edge 3)) (n : ℕ) :
    maskValue (traceMask D) n =
      ∑ y ∈ D, (n-2) ^ (Finset.univ.filter (fun j : Fin 3 => (y j).val = 2)).card := by
  unfold maskValue
  rw [← sum_traceMask D (fun y =>
    (n-2) ^ (Finset.univ.filter (fun j : Fin 3 => (y j).val = 2)).card)]
  apply Finset.sum_congr rfl
  intro i _
  have hi : twos i = (Finset.univ.filter
      (fun j : Fin 3 => (decodeEdge i.val j).val = 2)).card := by
    fin_cases i <;> decide
  simp only [hi]

private theorem above_of_lt {m : Mask} {cap v : ℕ} {ts : List (List Entry × Weight)}
    (hv : cap < v) (bound : above m ts = false → v ≤ cap) : above m ts = true := by
  cases e : above m ts
  · exact (Nat.not_le_of_gt hv (bound e)).elim
  · rfl

def Covers (t : ℕ) : Prop :=
  ∀ A B C : Mask,
    respects A predecessors = true → respects B predecessors = true →
    respects C predecessors = true →
    above A (familyTests t 0) = true → above B (familyTests t 1) = true →
    above C (familyTests t 2) = true →
    ∃ p, legal p = true ∧ hit A B C p = true

theorem sharp_upper (checks : ∀ t ≤ 3, Covers t) (n : ℕ) (hn : 3 ≤ n) : StrictCutoff n (offset n) := by
  intro F hsize
  change Rainbow F
  by_contra hnR
  obtain ⟨D, hD, hnD, hcard⟩ := ambient_trace_bridge hn F hnR
  let M := fun i : Fin 3 => traceMask (D i)
  have hres (i : Fin 3) : respects (M i) predecessors = true := respects_traceMask (hD i)
  have hbig (i : Fin 3) : offset n + i.val*n^2 < maskValue (M i) n := by
    change offset n + i.val*n^2 < maskValue (traceMask (D i)) n
    rw [trace_value]
    exact lt_of_lt_of_le (hsize i) (hcard i)
  apply hnD
  rcases lt_or_ge n 6 with small | large
  · interval_cases n
    · have h (i : Fin 3) : above (M i) (familyTests 0 i) = true :=
        above_of_lt (hbig i) (scalar0 _ _)
      obtain ⟨p, hl, hp⟩ := checks 0 (by decide) (M 0) (M 1) (M 2) (hres 0) (hres 1) (hres 2)
        (h 0) (h 1) (h 2)
      exact rainbow_of_legal_hit hl hp
    · have h (i : Fin 3) : above (M i) (familyTests 1 i) = true :=
        above_of_lt (hbig i) (scalar1 _ _)
      obtain ⟨p, hl, hp⟩ := checks 1 (by decide) (M 0) (M 1) (M 2) (hres 0) (hres 1) (hres 2)
        (h 0) (h 1) (h 2)
      exact rainbow_of_legal_hit hl hp
    · have h (i : Fin 3) : above (M i) (familyTests 2 i) = true :=
        above_of_lt (hbig i) (scalar2 _ _)
      obtain ⟨p, hl, hp⟩ := checks 2 (by decide) (M 0) (M 1) (M 2) (hres 0) (hres 1) (hres 2)
        (h 0) (h 1) (h 2)
      exact rainbow_of_legal_hit hl hp
  · have h (i : Fin 3) : above (M i) (familyTests 3 i) = true := by
      apply above_of_lt (hbig i)
      intro hh
      have hb := uniform (M i) i (n-5) hh
      simpa [show n-5+5=n by omega, offset, show n ≠ 3 by omega,
        show n ≠ 4 by omega, show n ≠ 5 by omega] using hb
    obtain ⟨p, hl, hp⟩ := checks 3 (by decide) (M 0) (M 1) (M 2) (hres 0) (hres 1) (hres 2)
      (h 0) (h 1) (h 2)
    exact rainbow_of_legal_hit hl hp

/-- Sharp minimum strict offset for the entire three-family, three-part slice. -/
theorem exact_of_cover (checks : ∀ t ≤ 3, Covers t) : ExactTarget := by
  intro n hn
  exact ⟨sharp_upper checks n hn, fun _ h => offset_le_of_strictCutoff hn h⟩

end RainbowMatching

#print axioms RainbowMatching.exact_of_cover
