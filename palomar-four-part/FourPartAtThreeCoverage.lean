module

public import FourPartAtThreeReplay

@[expose] public section

namespace RainbowParametric.FourPartAtThree

def single (i : Cell) : Mask := (1 : Mask) <<< i.val

theorem toSet_single (i : Cell) : toSet (single i) = {i} := by
  ext y
  simp only [mem_toSet, single, select, Finset.mem_singleton,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, y.isLt, decide_true, Bool.true_and]
  by_cases h : y.val < i.val
  · simp [h, show y ≠ i by intro e; subst y; omega]
  · by_cases e : y = i
    · subst y; simp
    · have hg : y.val > i.val := by
        have hn : y.val ≠ i.val := fun he => e (Fin.ext he)
        omega
      simp [h, e, show y.val - i.val ≠ 0 by omega]

/-- Add points only when their strict upper cone has already been generated. -/
def addUpsetPoint (m : Mask) (x : Cell) : List Mask :=
  if upper x &&& ~~~m = single x then [m ||| single x] else []

def nextUpsets (m : Mask) : List Mask := (List.finRange 81).flatMap (addUpsetPoint m)

def upsetMasks : Nat → List Mask
  | 0 => [0]
  | k+1 => ((upsetMasks k).flatMap nextUpsets).eraseDups

theorem fromSet_mem_upsetMasks (E : Finset Cell) (hE : Up E) :
    fromSet E ∈ upsetMasks E.card := by
  induction E using (measure Finset.card).wf.induction with
  | h E ih =>
    by_cases hzero : E.card = 0
    · have he : E = ∅ := Finset.card_eq_zero.mp hzero
      subst E
      have hz : fromSet (∅ : Finset Cell) = 0 := by
        apply toSet_injective
        rw [toSet_fromSet, zero_empty]
      simp [hz, upsetMasks]
    · let x := E.min' (Finset.card_pos.mp (by omega))
      have hx : x ∈ E := E.min'_mem _
      have hxMin (y) (hy : y ∈ E) : x ≤ y := E.min'_le y hy
      let E' := E.erase x
      have hup : Up E' := by
        intro z y hz hzy
        have hz' := Finset.mem_erase.mp hz
        refine Finset.mem_erase.mpr ⟨?_, hE hz'.2 hzy⟩
        intro he
        subst y
        exact (not_lt_of_ge (hxMin z hz'.2)) (pointwise_asymm hzy hz'.1)
      have hcard : E'.card = E.card - 1 := Finset.card_erase_of_mem hx
      have hrec := ih E' (by change E'.card < E.card; omega) hup
      have hstep : upper x &&& ~~~(fromSet E') = single x := by
        apply toSet_injective
        rw [toSet_andNot, toSet_fromSet, toSet_single]
        ext y
        rw [Finset.mem_sdiff, mem_upper, Finset.mem_singleton]
        constructor
        · rintro ⟨hxy,hy⟩
          by_contra he
          exact hy (Finset.mem_erase.mpr ⟨he,hE hx hxy⟩)
        · intro he
          subst y
          exact ⟨fun _ => le_rfl, by simp [E']⟩
      have hins : fromSet E' ||| single x = fromSet E := by
        apply toSet_injective
        rw [toSet_or, toSet_fromSet, toSet_single, toSet_fromSet]
        ext y
        simp [E', Finset.mem_erase, hx]
      have hs : E.card = E'.card + 1 := by omega
      rw [hs, upsetMasks, List.mem_eraseDups]
      apply List.mem_flatMap.mpr
      refine ⟨fromSet E', hrec, ?_⟩
      apply List.mem_flatMap.mpr
      exact ⟨x, List.mem_finRange x, by simp [addUpsetPoint, hstep, hins]⟩

def changeParts (p : Fin 4 → Fin 4) (m : Mask) : Mask :=
  fromBits fun i => select m (code (tuple i ∘ p))

theorem mem_changeParts (p : Fin 4 → Fin 4) (m : Mask) (i : Cell) :
    i ∈ toSet (changeParts p m) ↔ code (tuple i ∘ p) ∈ toSet m := by
  simp [changeParts, mem_toSet, select_fromBits]

theorem injective_of_mem_columnChoices {last : ℕ} {p : Fin (last+1) → Fin (last+1)}
    (hp : p ∈ columnChoices last) : Function.Injective p := by
  unfold columnChoices at hp
  exact List.nodup_ofFn.mp (of_decide_eq_true (List.mem_filter.mp hp).2)

def reindexCell (p : Fin 4 ≃ Fin 4) : Cell ≃ Cell where
  toFun i := code (tuple i ∘ p)
  invFun i := code (tuple i ∘ p.symm)
  left_inv i := by
    simp only [tuple_code]
    rw [show (tuple i ∘ p) ∘ p.symm = tuple i by funext j; simp]
    exact code_tuple i
  right_inv i := by
    simp only [tuple_code]
    rw [show (tuple i ∘ p.symm) ∘ p = tuple i by funext j; simp]
    exact code_tuple i

def reindexFamily (p : Fin 4 ≃ Fin 4) (A : Finset Cell) : Finset Cell :=
  A.map (reindexCell p.symm).toEmbedding

theorem mem_reindexFamily (p : Fin 4 ≃ Fin 4) (A : Finset Cell) (i : Cell) :
    i ∈ reindexFamily p A ↔ code (tuple i ∘ p) ∈ A := by
  unfold reindexFamily
  rw [Finset.mem_map]
  change (∃ x, x ∈ A ∧ reindexCell p.symm x = i) ↔ reindexCell p i ∈ A
  have hinv (z : Cell) : reindexCell p.symm (reindexCell p z) = z := (reindexCell p).left_inv z
  have hinv' (z : Cell) : reindexCell p (reindexCell p.symm z) = z := (reindexCell p).right_inv z
  constructor
  · rintro ⟨x,hx,hi⟩
    rwa [← hi, hinv']
  · intro hi
    exact ⟨_,hi,hinv i⟩

theorem reindex_down (p : Fin 4 ≃ Fin 4) {A : Finset Cell} (hd : Down A) :
    Down (reindexFamily p A) := by
  intro x y hy hxy
  rw [mem_reindexFamily] at hy ⊢
  apply hd hy
  intro j
  simp only [tuple_code, Function.comp_apply]
  exact hxy (p j)

theorem reindex_card (p : Fin 4 ≃ Fin 4) (A : Finset Cell) :
    (reindexFamily p A).card = A.card := Finset.card_map _

theorem reindex_noTriple (p : Fin 4 ≃ Fin 4) {A B C : Finset Cell} (h : NoTriple A B C) :
    NoTriple (reindexFamily p A) (reindexFamily p B) (reindexFamily p C) := by
  intro a ha b hb c hc hs
  rw [mem_reindexFamily] at ha hb hc
  apply h _ ha _ hb _ hc
  intro j
  simp only [tuple_code, Function.comp_apply]
  exact hs (p j)

theorem reindex_changeParts_compl (p : Fin 4 ≃ Fin 4) (m : Mask) :
    reindexFamily p (toSet (~~~m)) = toSet (~~~(changeParts p m)) := by
  ext i
  rw [mem_reindexFamily, toSet_complement, toSet_complement,
    Finset.mem_compl, Finset.mem_compl, mem_changeParts]

end RainbowParametric.FourPartAtThree

#print axioms RainbowParametric.FourPartAtThree.fromSet_mem_upsetMasks
