module

public import FourPartAtThreeBasics

@[expose] public section

namespace RainbowParametric.FourPartAtThree

def upper (x : Cell) : Mask := fromBits fun y => decide (pointwise x y)

theorem mem_upper (x y : Cell) : y ∈ toSet (upper x) ↔ pointwise x y := by
  simp [mem_toSet, upper, select_fromBits]

def separated (a b c : Cell) : Prop :=
  ∀ j, tuple a j ≠ tuple b j ∧ tuple a j ≠ tuple c j ∧ tuple b j ≠ tuple c j

instance (a b c : Cell) : Decidable (separated a b c) :=
  inferInstanceAs (Decidable (∀ j, tuple a j ≠ tuple b j ∧ tuple a j ≠ tuple c j ∧ tuple b j ≠ tuple c j))

def NoTriple (A B C : Finset Cell) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ¬ separated a b c

/-- The possible third cells for a fixed first upper bound and second cell.
    This table may be supplied by an independent generator and checked in pieces. -/
def completionMask (x b : Cell) : Mask :=
  fromBits fun c => (List.finRange 81).any fun a => decide (pointwise a x ∧ separated a b c)

def forbiddenWith (table : Cell → Cell → Mask) (C : Mask) (x : Cell) : Mask :=
  fromBits fun b => (table x b &&& C) != 0

theorem zero_empty : toSet (0 : Mask) = ∅ := by ext y; simp [mem_toSet, select]

theorem toSet_and (u v : Mask) : toSet (u &&& v) = toSet u ∩ toSet v := by
  ext i
  simp [Finset.mem_inter, mem_toSet, select]

theorem mem_forbiddenWith (table : Cell → Cell → Mask)
    (hsound : ∀ x b c, c ∈ toSet (table x b) → ∃ a, pointwise a x ∧ separated a b c)
    (C : Mask) (x b : Cell) (hb : b ∈ toSet (forbiddenWith table C x)) :
    ∃ a c, c ∈ toSet C ∧ pointwise a x ∧ separated a b c := by
  have hz : table x b &&& C ≠ 0 := by
    simpa [mem_toSet, forbiddenWith, select_fromBits] using hb
  have hnon : (toSet (table x b) ∩ toSet C).Nonempty := by
    rw [← toSet_and]
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [← zero_empty] at he
    exact hz (toSet_injective he)
  obtain ⟨c,hc⟩ := hnon
  obtain ⟨ht,hC⟩ := Finset.mem_inter.mp hc
  obtain ⟨a,ha,hr⟩ := hsound x b c ht
  exact ⟨a,c,hC,ha,hr⟩

theorem completionMask_sound (x b c : Cell) (hc : c ∈ toSet (completionMask x b)) :
    ∃ a, pointwise a x ∧ separated a b c := by
  have h : ((List.finRange 81).any fun a => decide (pointwise a x ∧ separated a b c)) = true := by
    simpa [mem_toSet, completionMask, select_fromBits] using hc
  obtain ⟨a, _, hh⟩ := List.any_eq_true.mp h
  exact ⟨a,of_decide_eq_true hh⟩

def count (m : Mask) : Nat := (toSet m).card

/-- Steps 0 through 80 exclude a point from the first family. Steps 81
through 161 force it into that family. A true result closes a branch. -/
def replay (tab : Cell → Cell → Mask) (C : Mask) : List Nat → Mask → Mask → Bool
  | [], U, V => decide (count U < 19 ∨ count V < 46)
  | s :: steps, U, V =>
    let x : Cell := Fin.ofNat 81 s
    let u := U &&& ~~~(upper x)
    let v := V &&& ~~~(forbiddenWith tab C x)
    if s < 81 then
      decide (count v < 46) && replay tab C steps u V
    else
      decide (count u < 19) && replay tab C steps U v

theorem replay_sound (tab : Cell → Cell → Mask)
    (hsound : ∀ x b c, c ∈ toSet (tab x b) → ∃ a, pointwise a x ∧ separated a b c)
    (C : Mask) (A B : Finset Cell)
    (Ad : Down A) (hA : 19 ≤ A.card) (hB : 46 ≤ B.card)
    (hNo : NoTriple A B (toSet C))
    (steps : List Nat) (U V : Mask) (hu : A ⊆ toSet U) (hv : B ⊆ toSet V)
    (h : replay tab C steps U V = true) : False := by
  induction steps generalizing U V with
  | nil =>
    change decide ((toSet U).card < 19 ∨ (toSet V).card < 46) = true at h
    have h' := of_decide_eq_true h
    have ha := Finset.card_le_card hu
    have hb := Finset.card_le_card hv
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
    change (if s < 81 then decide (count v < 46) && replay tab C steps u V
      else decide (count u < 19) && replay tab C steps U v) = true at h
    by_cases hs : s < 81
    · rw [if_pos hs, Bool.and_eq_true] at h
      have hsmall : (toSet v).card < 46 := of_decide_eq_true h.1
      have hx : x ∉ A := by
        intro ha
        have hb := Finset.card_le_card (shrinkB ha)
        omega
      exact ih u V (shrinkA hx) hv h.2
    · rw [if_neg hs, Bool.and_eq_true] at h
      have hsmall : (toSet u).card < 19 := of_decide_eq_true h.1
      have hx : x ∈ A := by
        by_contra ha
        have hbound := Finset.card_le_card (shrinkA ha)
        omega
      exact ih U v hu (shrinkB hx) h.2

end RainbowParametric.FourPartAtThree

#print axioms RainbowParametric.FourPartAtThree.replay_sound
