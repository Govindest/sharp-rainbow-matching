module

public import FlagshipFinite
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace FlagshipFinite

def ofBits (f : Fin 27 → Bool) : Mask :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem selected_ofBits (f : Fin 27 → Bool) {i : Nat} (hi : i < 27) :
    selected (ofBits f) i = f ⟨i,hi⟩ := by
  simp only [selected, ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi, Option.getD_some]

def maskPrefix (m : Mask) (k : Nat) : Mask :=
  ofBits fun j => decide (j.val < k) && selected m j.val

def insertBit (m : Mask) (k : Nat) : Mask :=
  ((1 : Mask) <<< k) ||| m

def eligible (m : Mask) (k : Nat) : Bool :=
  predecessors.all fun (i,j) => (i != k) || selected m j

def masks : Nat → List Mask
  | 0 => [0]
  | k+1 =>
    (masks k).flatMap fun m =>
      if eligible m k then [m, insertBit m k] else [m]

theorem predecessors_lt (i j : Nat) (hm : (i,j) ∈ predecessors) : j < i := by
  have h : predecessors.all (fun p => decide (p.2 < p.1)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h _ hm)

private theorem selected_prefix (m : Mask) (k : Nat) {i : Nat} (hi : i < 27) :
    selected (maskPrefix m k) i = (decide (i < k) && selected m i) :=
  selected_ofBits _ hi

private theorem selected_insertBit (m : Mask) (k : Nat) {i : Nat} (hi : i < 27) :
    selected (insertBit m k) i = (decide (i = k) || selected m i) := by
  simp only [selected, insertBit, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_one, hi, decide_true, Bool.true_and]
  by_cases he : i = k
  · subst i
    simp
  · by_cases h : i < k
    · simp [he,h]
    · simp [he,h,show i-k ≠ 0 by omega]

private theorem prefix_zero (m : Mask) : maskPrefix m 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  change selected (maskPrefix m 0) i = selected 0 i
  rw [selected_prefix _ _ hi]
  simp [selected]

private theorem prefix_full (m : Mask) : maskPrefix m 27 = m := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  change selected (maskPrefix m 27) i = selected m i
  rw [selected_prefix _ _ hi]
  simp [hi]

private theorem prefix_step (m : Mask) {k : Nat} (hk : k < 27) :
    maskPrefix m (k+1) = if selected m k then insertBit (maskPrefix m k) k else maskPrefix m k := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  change selected (maskPrefix m (k+1)) i = selected (if _ then _ else _) i
  rw [selected_prefix _ _ hi]
  by_cases h : selected m k
  · rw [if_pos h, selected_insertBit _ _ hi, selected_prefix _ _ hi]
    by_cases he : i = k
    · subst i
      simp [h]
    · by_cases hl : i < k
      · simp [hl, show i < k+1 by omega, he]
      · simp [hl, show ¬ i < k+1 by omega, he]
  · rw [if_neg h, selected_prefix _ _ hi]
    by_cases he : i = k
    · subst i
      simp [h]
    · by_cases hl : i < k
      · simp [hl, show i < k+1 by omega]
      · simp [hl, show ¬ i < k+1 by omega]

private theorem eligible_prefix (m : Mask) (hm : respects m predecessors = true)
    {k : Nat} (hk : k < 27) (hs : selected m k = true) : eligible (maskPrefix m k) k = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ hmem
  by_cases e : i = k
  · subst i
    have hj := predecessors_lt k j hmem
    have h : (!selected m k || selected m j) = true := List.all_eq_true.mp hm _ hmem
    have hj' : j < 27 := by omega
    change ((k != k) || selected (maskPrefix m k) j) = true
    rw [selected_prefix _ _ hj']
    simpa [hs, hj] using h
  · simp [e]

theorem prefix_mem_masks (m : Mask) (hm : respects m predecessors = true)
    (k : Nat) (hk : k ≤ 27) : maskPrefix m k ∈ masks k := by
  induction k with
  | zero => simp [masks, prefix_zero]
  | succ k ih =>
    have hlt : k < 27 := by omega
    have hx := ih (Nat.le_of_lt hlt)
    rw [prefix_step m hlt, masks]
    apply List.mem_flatMap.mpr
    refine ⟨maskPrefix m k, hx, ?_⟩
    by_cases h : selected m k
    · simp [h, eligible_prefix m hm hlt h]
    · by_cases e : eligible (maskPrefix m k) k <;> simp [h,e]

theorem mem_masks (m : Mask) (hm : respects m predecessors = true) : m ∈ masks 27 := by
  simpa only [prefix_full] using prefix_mem_masks m hm 27 (by decide)

theorem extend_cover {ts : List (List Entry × Weight)} {fs : List Mask}
    (h : (masks 27).all (fun m => !above m ts || containsOne m fs) = true)
    (m : Mask) (hm : respects m predecessors = true) (ha : above m ts = true) :
    containsOne m fs = true := by
  simpa [ha] using List.all_eq_true.mp h m (mem_masks m hm)

#print axioms mem_masks
#print axioms extend_cover

end FlagshipFinite
