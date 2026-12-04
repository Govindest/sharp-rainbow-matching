module

public import ExpandedThresholds
public import SmallLowerBounds
public import Mathlib.Order.Preorder.Finite

@[expose] public section

namespace RainbowParametric.FourPartAtThree

abbrev Cell := Fin 81
abbrev Mask := BitVec 81

/-- Base-three digit, with the first part least significant. -/
def tuple (i : Cell) (j : Fin 4) : Fin 3 := ⟨i.val / 3 ^ j.val % 3, Nat.mod_lt _ (by decide)⟩

def code (e : Edge 4 3) : Cell :=
  ⟨(e 0).val + 3*(e 1).val + 9*(e 2).val + 27*(e 3).val, by
    have h0 := (e 0).isLt
    have h1 := (e 1).isLt
    have h2 := (e 2).isLt
    have h3 := (e 3).isLt
    omega⟩

theorem code_tuple (i : Cell) : code (tuple i) = i := by
  apply Fin.ext
  norm_num [code, tuple, Fin.isValue, Fin.val_zero, Fin.val_one]
  have hi := i.isLt
  omega

theorem tuple_code (e : Edge 4 3) : tuple (code e) = e := by
  have h0 := (e 0).isLt
  have h1 := (e 1).isLt
  have h2 := (e 2).isLt
  have h3 := (e 3).isLt
  funext j
  apply Fin.ext
  fin_cases j <;> unfold tuple code <;> norm_num <;> omega

def cellEquiv : Cell ≃ Edge 4 3 := ⟨tuple, code, code_tuple, tuple_code⟩

def pointwise (x y : Cell) : Prop := ∀ j, tuple x j ≤ tuple y j

instance (x y : Cell) : Decidable (pointwise x y) := inferInstanceAs (Decidable (∀ j, tuple x j ≤ tuple y j))

def Down (A : Finset Cell) : Prop := ∀ ⦃x y⦄, y ∈ A → pointwise x y → x ∈ A

def Up (A : Finset Cell) : Prop := ∀ ⦃x y⦄, x ∈ A → pointwise x y → y ∈ A

theorem pointwise_asymm {x y : Cell} (h : pointwise x y) (hne : x ≠ y) : x < y := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have hx := congrArg Fin.val (code_tuple x)
  have hy := congrArg Fin.val (code_tuple y)
  have hxy : x.val ≠ y.val := fun he => hne (Fin.ext he)
  simp only [Fin.le_def] at h0 h1 h2 h3
  change (tuple x 0).val + 3*(tuple x 1).val + 9*(tuple x 2).val + 27*(tuple x 3).val = x.val at hx
  change (tuple y 0).val + 3*(tuple y 1).val + 9*(tuple y 2).val + 27*(tuple y 3).val = y.val at hy
  change x.val < y.val
  omega

theorem trim_down (C : Finset Cell) (hc : Down C) (k : Nat) (hk : k ≤ C.card) :
    ∃ D ⊆ C, D.card = k ∧ Down D := by
  induction C using (measure Finset.card).wf.induction with
  | h C ih =>
    by_cases he : C.card = k
    · exact ⟨C, Finset.Subset.rfl, he, hc⟩
    · have hlt : k < C.card := by omega
      have hne : C.Nonempty := Finset.card_pos.mp (by omega)
      let m := C.max' hne
      have hm : m ∈ C := Finset.max'_mem C hne
      have hcard := Finset.card_erase_of_mem hm
      have hd : Down (C.erase m) := by
        intro x y hy hxy
        obtain ⟨hym,hyc⟩ := Finset.mem_erase.mp hy
        refine Finset.mem_erase.mpr ⟨?_, hc hyc hxy⟩
        intro heq
        subst x
        exact (not_lt_of_ge (Finset.le_max' C y hyc)) (pointwise_asymm hxy (Ne.symm hym))
      obtain ⟨D, hs, hD, hDd⟩ := ih (C.erase m) (by change (C.erase m).card < C.card; omega)
        hd (by omega)
      exact ⟨D, hs.trans (Finset.erase_subset _ _), hD, hDd⟩

def select (m : Mask) (i : Cell) : Bool := m.getLsbD i.val

def toSet (m : Mask) : Finset Cell := Finset.univ.filter (fun i => select m i)

theorem mem_toSet (m : Mask) (i : Cell) : i ∈ toSet m ↔ select m i = true := by
  simp [toSet]

def fromBits (f : Cell → Bool) : Mask :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem select_fromBits (f : Cell → Bool) (i : Cell) : select (fromBits f) i = f i := by
  simp only [select, fromBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]

theorem toSet_fromBits (f : Cell → Bool) : toSet (fromBits f) = Finset.univ.filter (fun i => f i) := by
  ext i
  simp [mem_toSet, select_fromBits]

def fromSet (s : Finset Cell) : Mask := fromBits (fun i => decide (i ∈ s))

theorem toSet_fromSet (s : Finset Cell) : toSet (fromSet s) = s := by
  ext i
  simp [mem_toSet, fromSet, select_fromBits]

theorem toSet_injective : Function.Injective toSet := by
  intro u v h
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  change select u ⟨i,hi⟩ = select v ⟨i,hi⟩
  exact Bool.eq_iff_iff.mpr ((mem_toSet u ⟨i,hi⟩).symm.trans (h ▸ mem_toSet v ⟨i,hi⟩))

theorem toSet_andNot (u v : Mask) : toSet (u &&& ~~~v) = toSet u \ toSet v := by
  ext i
  rw [Finset.mem_sdiff, mem_toSet, mem_toSet, mem_toSet]
  change (u &&& ~~~v).getLsbD i.val = true ↔ _
  simp [BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt, select]

theorem toSet_or (u v : Mask) : toSet (u ||| v) = toSet u ∪ toSet v := by
  ext i
  rw [Finset.mem_union, mem_toSet, mem_toSet, mem_toSet]
  change (u ||| v).getLsbD i.val = true ↔ _
  simp [BitVec.getLsbD_or, select]

theorem toSet_complement (u : Mask) : toSet (~~~u) = (toSet u)ᶜ := by
  ext i
  rw [Finset.mem_compl, mem_toSet, mem_toSet]
  change (~~~u).getLsbD i.val = true ↔ _
  simp [BitVec.getLsbD_not, i.isLt, select]

def full : Mask := ~~~0

theorem toSet_full : toSet full = Finset.univ := by
  change toSet (~~~(0 : Mask)) = _
  rw [toSet_complement]
  have hz : toSet (0 : Mask) = ∅ := by ext x; simp [mem_toSet, select]
  rw [hz]
  exact Finset.compl_empty

end RainbowParametric.FourPartAtThree
