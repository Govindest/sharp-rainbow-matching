module

public import FourPartWeightedReplay

@[expose] public section

namespace RainbowParametric.FourPartAtThree

/-- An untrusted certificate can either justify one forced inclusion or
exclusion, or branch on both possibilities at a selected trace cell. -/
inductive ShrinkProof where
  | leaf
  | exclude (x : Cell) (next : ShrinkProof)
  | forceIn (x : Cell) (next : ShrinkProof)
  | split (x : Cell) (absent present : ShrinkProof)

def checkTree (weight : Cell → Nat) (neededA neededB : Nat)
    (bad : Cell → Mask) : ShrinkProof → Mask → Mask → Bool
  | .leaf, U, V =>
    decide (maskWeight weight U < neededA ∨ maskWeight weight V < neededB)
  | .exclude x next, U, V =>
    decide (maskWeight weight (V &&& ~~~(bad x)) < neededB) &&
      checkTree weight neededA neededB bad next (U &&& ~~~(upper x)) V
  | .forceIn x next, U, V =>
    decide (maskWeight weight (U &&& ~~~(upper x)) < neededA) &&
      checkTree weight neededA neededB bad next U (V &&& ~~~(bad x))
  | .split x absent present, U, V =>
    checkTree weight neededA neededB bad absent (U &&& ~~~(upper x)) V &&
      checkTree weight neededA neededB bad present U (V &&& ~~~(bad x))

/-- Each checked tree excludes an obstruction inside the supplied domains.
The checker consumes only a sound conflict table. Its generation is untrusted. -/
theorem checkTree_sound (weight : Cell → Nat) (neededA neededB : Nat) (bad : Cell → Mask)
    (A B : Finset Cell) (hA : neededA ≤ ∑ a ∈ A, weight a)
    (hB : neededB ≤ ∑ b ∈ B, weight b)
    (down : Down A)
    (hbad : ∀ x ∈ A, ∀ b ∈ B, b ∉ toSet (bad x))
    (proof : ShrinkProof) (U V : Mask) (hu : A ⊆ toSet U) (hv : B ⊆ toSet V)
    (checked : checkTree weight neededA neededB bad proof U V = true) : False := by
  have removeA (x : Cell) (U : Mask) (hu : A ⊆ toSet U) (hx : x ∉ A) :
      A ⊆ toSet (U &&& ~~~(upper x)) := by
    intro a ha
    rw [toSet_andNot, Finset.mem_sdiff]
    exact ⟨hu ha, fun h => hx (down ha ((mem_upper x a).mp h))⟩
  have removeB (x : Cell) (V : Mask) (hv : B ⊆ toSet V) (hx : x ∈ A) :
      B ⊆ toSet (V &&& ~~~(bad x)) := by
    intro b hb
    rw [toSet_andNot, Finset.mem_sdiff]
    exact ⟨hv hb, hbad x hx b hb⟩
  induction proof generalizing U V with
  | leaf =>
    have h : maskWeight weight U < neededA ∨ maskWeight weight V < neededB :=
      of_decide_eq_true checked
    exact h.elim (fun h => h.not_ge (hA.trans (weight_le_of_subset weight hu)))
      (fun h => h.not_ge (hB.trans (weight_le_of_subset weight hv)))
  | exclude x next ih =>
    rw [checkTree, Bool.and_eq_true] at checked
    have hx : x ∉ A := fun hx =>
      (of_decide_eq_true checked.1).not_ge
        (hB.trans (weight_le_of_subset weight (removeB x V hv hx)))
    exact ih _ _ (removeA x U hu hx) hv checked.2
  | forceIn x next ih =>
    rw [checkTree, Bool.and_eq_true] at checked
    by_cases hx : x ∈ A
    · exact ih _ _ hu (removeB x V hv hx) checked.2
    · exact (of_decide_eq_true checked.1).not_ge
        (hA.trans (weight_le_of_subset weight (removeA x U hu hx)))
  | split x absent present no yes =>
    rw [checkTree, Bool.and_eq_true] at checked
    by_cases hx : x ∈ A
    · exact yes _ _ hu (removeB x V hv hx) checked.2
    · exact no _ _ (removeA x U hu hx) hv checked.1

/-- Apply a checked tree directly to a fixed third trace, using a
generically validated table of complementary assignments. -/
theorem noTriple_impossible_of_tree (weight : Cell → Nat) (neededA neededB : Nat)
    (table : Cell → Cell → Mask)
    (tableSound : ∀ x b c, c ∈ toSet (table x b) →
      ∃ a, pointwise a x ∧ separated a b c)
    (third : Mask) (A B : Finset Cell) (down : Down A)
    (hA : neededA ≤ ∑ a ∈ A, weight a) (hB : neededB ≤ ∑ b ∈ B, weight b)
    (hNo : NoTriple A B (toSet third))
    (proof : ShrinkProof) (U V : Mask) (hu : A ⊆ toSet U) (hv : B ⊆ toSet V)
    (hcheck : checkTree weight neededA neededB (forbiddenWith table third) proof U V = true) :
    False := by
  refine checkTree_sound _ _ _ _ A B hA hB down ?_ proof U V hu hv hcheck
  intro x hx b hb hforbidden
  obtain ⟨a, c, hc, ha, hsep⟩ := mem_forbiddenWith table tableSound third x b hforbidden
  exact hNo a (down hx ha) b hb c hc hsep

end RainbowParametric.FourPartAtThree

#print axioms RainbowParametric.FourPartAtThree.checkTree_sound

#print axioms RainbowParametric.FourPartAtThree.noTriple_impossible_of_tree
