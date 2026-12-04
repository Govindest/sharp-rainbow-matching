module

public import FourPartAtThreeReplay
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace RainbowParametric.FourPartAtThree

def maskWeight (weight : Cell → Nat) (m : Mask) : Nat :=
  ∑ a ∈ toSet m, weight a

theorem weight_le_of_subset (weight : Cell → Nat) {S : Finset Cell} {m : Mask}
    (h : S ⊆ toSet m) : (∑ a ∈ S, weight a) ≤ maskWeight weight m :=
  Finset.sum_le_sum_of_subset h

/-- Steps 0 through 80 exclude a point from the first family. Steps 81
through 161 force it into that family. A true result closes a branch. -/
def weightedReplay (weight : Cell → Nat) (needA needB : Nat) (tab : Cell → Cell → Mask) (C : Mask) : List Nat → Mask → Mask → Bool
  | [], U, V => decide (maskWeight weight U < needA ∨ maskWeight weight V < needB)
  | s :: steps, U, V =>
    let x : Cell := Fin.ofNat 81 s
    let u := U &&& ~~~(upper x)
    let v := V &&& ~~~(forbiddenWith tab C x)
    if s < 81 then
      decide (maskWeight weight v < needB) && weightedReplay weight needA needB tab C steps u V
    else
      decide (maskWeight weight u < needA) && weightedReplay weight needA needB tab C steps U v

theorem weightedReplay_sound (weight : Cell → Nat) (needA needB : Nat) (tab : Cell → Cell → Mask)
    (hsound : ∀ x b c, c ∈ toSet (tab x b) → ∃ a, pointwise a x ∧ separated a b c)
    (C : Mask) (A B : Finset Cell)
    (Ad : Down A) (hA : needA ≤ ∑ a ∈ A, weight a) (hB : needB ≤ ∑ b ∈ B, weight b)
    (hNo : NoTriple A B (toSet C))
    (steps : List Nat) (U V : Mask) (hu : A ⊆ toSet U) (hv : B ⊆ toSet V)
    (h : weightedReplay weight needA needB tab C steps U V = true) : False := by
  induction steps generalizing U V with
  | nil =>
    change decide (maskWeight weight U < needA ∨ maskWeight weight V < needB) = true at h
    have h' := of_decide_eq_true h
    have ha := weight_le_of_subset weight hu
    have hb := weight_le_of_subset weight hv
    omega
  | cons s steps ih =>
    let x : Cell := Fin.ofNat 81 s
    let u := U &&& ~~~(upper x)
    let v := V &&& ~~~(forbiddenWith tab C x)
    have shrinkB (hx : x ∈ A) : B ⊆ toSet v := by
      intro b hb
      change b ∈ toSet (V &&& ~~~(forbiddenWith tab C x))
      rw [toSet_andNot, Finset.mem_sdiff]
      refine ⟨hv hb, ?_⟩
      intro hfor
      obtain ⟨a,c,hc,ha,hr⟩ := mem_forbiddenWith tab hsound C x b hfor
      exact hNo a (Ad hx ha) b hb c hc hr
    have shrinkA (hx : x ∉ A) : A ⊆ toSet u := by
      intro a ha
      change a ∈ toSet (U &&& ~~~(upper x))
      rw [toSet_andNot, Finset.mem_sdiff]
      refine ⟨hu ha, ?_⟩
      intro hfor
      exact hx (Ad ha ((mem_upper x a).mp hfor))
    change (if s < 81 then decide (maskWeight weight v < needB) && weightedReplay weight needA needB tab C steps u V
      else decide (maskWeight weight u < needA) && weightedReplay weight needA needB tab C steps U v) = true at h
    by_cases hs : s < 81
    · rw [if_pos hs, Bool.and_eq_true] at h
      have hsmall : maskWeight weight v < needB := of_decide_eq_true h.1
      have hx : x ∉ A := by
        intro ha
        have hb := weight_le_of_subset weight (shrinkB ha)
        omega
      exact ih u V (shrinkA hx) hv h.2
    · rw [if_neg hs, Bool.and_eq_true] at h
      have hsmall : maskWeight weight u < needA := of_decide_eq_true h.1
      have hx : x ∈ A := by
        by_contra ha
        have hbound := weight_le_of_subset weight (shrinkA ha)
        omega
      exact ih U v hu (shrinkB hx) h.2

end RainbowParametric.FourPartAtThree

#print axioms RainbowParametric.FourPartAtThree.weightedReplay_sound
