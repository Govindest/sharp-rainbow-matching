module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Push
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Choose

@[expose] public section

set_option autoImplicit false

namespace RainbowParametric

abbrev Edge (parts n : ℕ) := Fin parts → Fin n
abbrev Families (colours parts n : ℕ) := Fin colours → Finset (Edge parts n)

def Rainbow {colours parts n : ℕ} (F : Families colours parts n) : Prop :=
  ∃ e : Fin colours → Edge parts n, (∀ i, e i ∈ F i) ∧
    ∀ j, Function.Injective (fun i => e i j)

variable {colours parts n : ℕ}

/-- Replace one coordinate, leaving every other coordinate unchanged. -/
def put (j : Fin parts) (a : Fin n) (x : Edge parts n) : Edge parts n := Function.update x j a

@[simp] theorem put_same (j : Fin parts) (a : Fin n) (x : Edge parts n) :
    put j a x j = a := by simp [put]

theorem put_other {j k : Fin parts} (h : k ≠ j) (a : Fin n) (x : Edge parts n) :
    put j a x k = x k := by simp [put, h]

@[simp] theorem put_self (j : Fin parts) (x : Edge parts n) : put j (x j) x = x := by
  funext k
  by_cases h : k = j
  · subst k; simp
  · simp [put_other h]

@[simp] theorem put_put (j : Fin parts) (a b : Fin n) (x : Edge parts n) :
    put j a (put j b x) = put j a x := by
  funext k
  by_cases h : k = j
  · subst k; simp
  · simp [put_other h]

/-- Move a `q`-tuple to `p` only if its counterpart is absent in `A`. -/
noncomputable def step (j : Fin parts) (p q : Fin n) (A : Finset (Edge parts n))
    (x : Edge parts n) : Edge parts n := by
  classical
  exact if x j = q ∧ put j p x ∉ A then put j p x else x

/-- A single family's shift, using membership in the original family. -/
noncomputable def shift (j : Fin parts) (p q : Fin n) (A : Finset (Edge parts n)) :
    Finset (Edge parts n) := by
  classical
  exact A.image (step j p q A)

/-- The same coordinate and levels are used in every colour. -/
noncomputable def simultaneous (j : Fin parts) (p q : Fin n) (F : Families colours parts n) : Families colours parts n :=
  fun i => shift j p q (F i)

theorem mem_shift {j : Fin parts} {p q : Fin n} {A : Finset (Edge parts n)} {y : Edge parts n} :
    y ∈ shift j p q A ↔ ∃ x ∈ A, step j p q A x = y := by
  classical
  exact Finset.mem_image

theorem step_injOn (j : Fin parts) (p q : Fin n) (A : Finset (Edge parts n)) :
    Set.InjOn (step j p q A) (↑A : Set (Edge parts n)) := by
  classical
  intro x hx y hy he
  change x ∈ A at hx
  change y ∈ A at hy
  by_cases hx' : x j = q ∧ put j p x ∉ A <;>
    by_cases hy' : y j = q ∧ put j p y ∉ A <;>
    unfold step at he
  · rw [if_pos hx', if_pos hy'] at he
    have h := congrArg (put j q) he
    rw [put_put, put_put] at h
    have hxq : put j q x = x := by rw [← hx'.1, put_self]
    have hyq : put j q y = y := by rw [← hy'.1, put_self]
    rwa [hxq, hyq] at h
  · rw [if_pos hx', if_neg hy'] at he
    exact (hx'.2 (he ▸ hy)).elim
  · rw [if_neg hx', if_pos hy'] at he
    exact (hy'.2 (he ▸ hx)).elim
  · rwa [if_neg hx', if_neg hy'] at he

theorem card_shift (j : Fin parts) (p q : Fin n) (A : Finset (Edge parts n)) :
    (shift j p q A).card = A.card := by
  classical
  exact Finset.card_image_of_injOn (step_injOn j p q A)

/-- Any newly present edge is at `p` and comes from its `q` counterpart. -/
theorem new_mem {j : Fin parts} {p q : Fin n} {A : Finset (Edge parts n)} {y : Edge parts n}
    (hy : y ∈ shift j p q A) (hnew : y ∉ A) : y j = p ∧ put j q y ∈ A := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_shift.mp hy
  by_cases h : x j = q ∧ put j p x ∉ A
  · rw [step, if_pos h]
    refine ⟨put_same j p x, ?_⟩
    rw [put_put, ← h.1, put_self]
    exact hx
  · rw [step, if_neg h] at hnew
    exact (hnew hx).elim

/-- A surviving `q` edge was present originally, as was its `p` counterpart. -/
theorem high_mem {j : Fin parts} {p q : Fin n} {A : Finset (Edge parts n)} {y : Edge parts n}
    (hpq : p ≠ q) (hy : y ∈ shift j p q A) (hq : y j = q) :
    y ∈ A ∧ put j p y ∈ A := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_shift.mp hy
  by_cases h : x j = q ∧ put j p x ∉ A
  · rw [step, if_pos h, put_same] at hq
    exact (hpq hq).elim
  · rw [step, if_neg h] at hq ⊢
    exact ⟨hx, by by_contra hmiss; exact h ⟨hq, hmiss⟩⟩

/-- A rainbow of the shifted families can be repaired in the original families. -/
theorem rainbow_of_simultaneous {j : Fin parts} {p q : Fin n} (hpq : p ≠ q)
    {F : Families colours parts n} (h : Rainbow (simultaneous j p q F)) : Rainbow F := by
  classical
  obtain ⟨e, hm, hi⟩ := h
  by_cases hall : ∀ i, e i ∈ F i
  · exact ⟨e, hall, hi⟩
  obtain ⟨a, ha⟩ := not_forall.mp hall
  have ha' := new_mem (hm a) ha
  let s := Equiv.swap p q
  refine ⟨fun i => put j (s (e i j)) (e i), ?_, ?_⟩
  · intro i
    by_cases hp : e i j = p
    · have hia : i = a := hi j (hp.trans ha'.1.symm)
      subst i
      simpa [s, hp] using ha'.2
    · by_cases hq : e i j = q
      · simpa [s, hq] using (high_mem hpq (hm i) hq).2
      · have horig : e i ∈ F i := by
          by_contra hnew
          exact hp (new_mem (hm i) hnew).1
        simpa [s, Equiv.swap_apply_of_ne_of_ne hp hq] using horig
  · intro k
    by_cases hk : k = j
    · subst k
      intro i l hEq
      apply hi j
      apply s.injective
      simpa only [put_same] using hEq
    · intro i l hEq
      apply hi k
      simpa only [put_other hk] using hEq

/-- The two guarantees of the simultaneous shift, stated together. -/
theorem simultaneous_spec {j : Fin parts} {p q : Fin n} (hpq : p ≠ q)
    (F : Families colours parts n) :
    (∀ i, (simultaneous j p q F i).card = (F i).card) ∧
      (¬ Rainbow F → ¬ Rainbow (simultaneous j p q F)) :=
  ⟨fun i => card_shift j p q (F i), fun hn h => hn (rainbow_of_simultaneous hpq h)⟩

/-! ### Trace indexed by the number of colours -/

/-- Downward closure in the coordinatewise order. Levels are represented by
`Fin n`, so mathematical level 1 is represented by 0. -/
def Downset (A : Finset (Edge parts n)) : Prop :=
  ∀ ⦃x y : Edge parts n⦄, y ∈ A → (∀ j, x j ≤ y j) → x ∈ A

def liftEdge (hn : colours ≤ n) (x : Edge parts colours) : Edge parts n := fun j => Fin.castLE hn (x j)

def trace (hn : colours ≤ n) (A : Finset (Edge parts n)) : Finset (Edge parts colours) :=
  Finset.univ.filter (fun x => liftEdge hn x ∈ A)

@[simp] theorem mem_trace (hn : colours ≤ n) (A : Finset (Edge parts n)) (x : Edge parts colours) :
    x ∈ trace hn A ↔ liftEdge hn x ∈ A := by simp [trace]

def below (f : Fin colours → Fin n) (i : Fin colours) : Finset (Fin colours) :=
  Finset.univ.filter (fun k => f k < f i)

theorem below_card_lt_colours (f : Fin colours → Fin n) (i : Fin colours) :
    (below f i).card < colours := by
  suffices h : (below f i).card < (Finset.univ : Finset (Fin colours)).card by
    simpa only [Finset.card_fin] using h
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
  intro h
  have hi : i ∈ below f i := h.symm ▸ (Finset.mem_univ i)
  simp [below] at hi

private theorem below_card_le_val (f : Fin colours → Fin n) (hf : Function.Injective f)
    (i : Fin colours) : (below f i).card ≤ (f i).val := by
  rw [← Finset.card_range (f i).val]
  apply Finset.card_le_card_of_injOn (fun k => (f k).val)
  · intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_filter.mp hk).2)
  · intro a _ b _ hab
    exact hf (Fin.ext hab)

private theorem below_card_strict (f : Fin colours → Fin n) {i k : Fin colours} (h : f i < f k) :
    (below f i).card < (below f k).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hl).2).trans h⟩
  · intro he
    have hi : i ∈ below f k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [← he] at hi
    simp [below] at hi

/-- Zero-based rank among the colours in a fixed coordinate. -/
def rank (f : Fin colours → Fin n) (i : Fin colours) : Fin colours :=
  ⟨(below f i).card, below_card_lt_colours f i⟩

theorem rank_injective (f : Fin colours → Fin n) (hf : Function.Injective f) :
    Function.Injective (rank f) := by
  intro i k h
  have hcard : (below f i).card = (below f k).card := congrArg Fin.val h
  rcases lt_trichotomy (f i) (f k) with hlt | heq | hgt
  · exact ((below_card_strict f hlt).ne hcard).elim
  · exact hf heq
  · exact ((below_card_strict f hgt).ne hcard.symm).elim

theorem cast_rank_le (hn : colours ≤ n) (f : Fin colours → Fin n) (hf : Function.Injective f)
    (i : Fin colours) : Fin.castLE hn (rank f i) ≤ f i := below_card_le_val f hf i

/-- Rank in each coordinate without changing the colour. -/
theorem rainbow_trace_iff (hn : colours ≤ n) (F : Families colours parts n)
    (hd : ∀ i, Downset (F i)) : Rainbow (fun i => trace hn (F i)) ↔ Rainbow F := by
  constructor
  · rintro ⟨e, hm, hi⟩
    refine ⟨fun i => liftEdge hn (e i), fun i => (mem_trace _ _ _).mp (hm i), ?_⟩
    intro j i k h
    exact hi j (Fin.castLE_injective hn h)
  · rintro ⟨e, hm, hi⟩
    refine ⟨fun i j => rank (fun k => e k j) i, ?_, fun j => rank_injective _ (hi j)⟩
    intro i
    apply (mem_trace _ _ _).mpr
    exact hd i (hm i) (fun j => cast_rank_le hn _ (hi j) i)

/-! ### Termination of simultaneous downward shifts -/
open scoped BigOperators

/-- The natural-number potential counts all coordinate values, with colours. -/
def edgeWeight (x : Edge parts n) : ℕ := ∑ j, (x j).val

def familyPotential (F : Families colours parts n) : ℕ := ∑ i, ∑ x ∈ F i, edgeWeight x

private theorem step_weight_le {j : Fin parts} {p q : Fin n} (hpq : p < q)
    (A : Finset (Edge parts n)) (x : Edge parts n) :
    edgeWeight (step j p q A x) ≤ edgeWeight x := by
  classical
  unfold step
  split
  · rename_i h
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k = j
    · subst k
      rw [put_same, h.1]
      exact le_of_lt hpq
    · rw [put_other hk]
  · exact le_rfl

private theorem step_weight_lt {j : Fin parts} {p q : Fin n} (hpq : p < q)
    {A : Finset (Edge parts n)} {x : Edge parts n} (hq : x j = q) (hmiss : put j p x ∉ A) :
    edgeWeight (step j p q A x) < edgeWeight x := by
  classical
  rw [step, if_pos ⟨hq, hmiss⟩]
  apply Finset.sum_lt_sum
  · intro k _
    by_cases hk : k = j
    · subst k
      rw [put_same, hq]
      exact le_of_lt hpq
    · rw [put_other hk]
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [put_same, hq]
    exact hpq

/-- A shift to a smaller address strictly decreases the potential if a tuple moves. -/
theorem simultaneous_potential_lt {j : Fin parts} {p q : Fin n} (hpq : p < q)
    {F : Families colours parts n} {i : Fin colours} {x : Edge parts n}
    (hx : x ∈ F i) (hq : x j = q) (hmiss : put j p x ∉ F i) :
    familyPotential (simultaneous j p q F) < familyPotential F := by
  classical
  have himage (k : Fin colours) :
      (∑ y ∈ simultaneous j p q F k, edgeWeight y) =
        ∑ y ∈ F k, edgeWeight (step j p q (F k) y) := by
    unfold simultaneous shift
    exact Finset.sum_image (step_injOn j p q (F k))
  unfold familyPotential
  simp_rw [himage]
  apply Finset.sum_lt_sum
  · intro k _
    exact Finset.sum_le_sum (fun y _ => step_weight_le hpq (F k) y)
  · exact ⟨i, Finset.mem_univ _, Finset.sum_lt_sum
      (fun y _ => step_weight_le hpq (F i) y) ⟨x, hx, step_weight_lt hpq hq hmiss⟩⟩

/-- Lowering one coordinate at a time suffices for downward closure. -/
theorem downset_of_put_closed {A : Finset (Edge parts n)}
    (h : ∀ x ∈ A, ∀ j p, p < x j → put j p x ∈ A) : Downset A := by
  classical
  intro x y hy hxy
  have hpatch (s : Finset (Fin parts)) : (fun j => if j ∈ s then x j else y j) ∈ A := by
    induction s using Finset.induction_on with
    | empty => simpa using hy
    | @insert j s hj ih =>
      let z : Edge parts n := fun k => if k ∈ s then x k else y k
      have hz : z j = y j := if_neg hj
      have he : (fun k => if k ∈ insert j s then x k else y k) = put j (x j) z := by
        funext k
        by_cases hk : k = j
        · subst k; simp
        · simp [put_other hk, z, hk]
      rw [he]
      rcases (hxy j).lt_or_eq with hlt | heq
      · exact h z ih j (x j) (hz.symm ▸ hlt)
      · rw [heq, ← hz, put_self]
        exact ih
  simpa using hpatch Finset.univ

/-- Reachability by a finite sequence of effective simultaneous downward shifts. -/
inductive Compression {colours parts n : ℕ} : Families colours parts n → Families colours parts n → Prop
  | refl (F : Families colours parts n) : Compression F F
  | push {F G : Families colours parts n} {j : Fin parts} {i : Fin colours} {p q : Fin n} {x : Edge parts n}
      (hpq : p < q) (hx : x ∈ F i) (hq : x j = q) (hmiss : put j p x ∉ F i)
      (tail : Compression (simultaneous j p q F) G) : Compression F G

/-- Compression terminates even if the initial families already have a rainbow. -/
theorem exists_downset_compression (F : Families colours parts n) :
    ∃ G : Families colours parts n, Compression F G ∧ ∀ i, Downset (G i) := by
  classical
  induction F using (measure familyPotential).wf.induction with
  | h F ih =>
    by_cases hclosed : ∀ (i : Fin colours) (x : Edge parts n), x ∈ F i →
        ∀ (j : Fin parts) (p : Fin n), p < x j → put j p x ∈ F i
    · exact ⟨F, .refl F, fun i => downset_of_put_closed (hclosed i)⟩
    · push Not at hclosed
      obtain ⟨i, x, hx, j, p, hp, hmiss⟩ := hclosed
      obtain ⟨G, hG, hd⟩ := ih (simultaneous j p (x j) F)
        (simultaneous_potential_lt hp hx rfl hmiss)
      exact ⟨G, .push hp hx rfl hmiss hG, hd⟩

/-- Finite compression preserves all sizes and cannot create a rainbow. -/
theorem Compression.spec {F G : Families colours parts n} (h : Compression F G) :
    (∀ i, (G i).card = (F i).card) ∧ (¬ Rainbow F → ¬ Rainbow G) := by
  induction h with
  | refl => exact ⟨fun _ => rfl, id⟩
  | @push F _ j _ _ _ _ hpq _ _ _ _ ih =>
    have hs := simultaneous_spec (j := j) hpq.ne F
    exact ⟨fun i => (ih.1 i).trans (hs.1 i), fun hF => ih.2 (hs.2 hF)⟩

variable {last : ℕ}

/-- Clamp each coordinate to the top level of the trace. -/
def clamp (x : Edge parts n) : Edge parts (last + 1) := fun j => ⟨min (x j).val last, by omega⟩

/-- All edges whose clamps lie in the specified trace. -/
def clampExtension (D : Finset (Edge parts (last + 1))) : Finset (Edge parts n) :=
  Finset.univ.filter (fun x => clamp x ∈ D)

private def clampLevelEquiv (hn : last + 1 ≤ n) (a : Fin (last + 1)) :
    {b : Fin n // min b.val last = a.val} ≃ Fin (if a.val = last then n - last else 1) where
  toFun b := ⟨b.val.val - a.val, by
    have hb := b.property
    have hb' := b.val.isLt
    have ha := a.isLt
    split <;> omega⟩
  invFun t := by
    have ht := t.isLt
    have ha := a.isLt
    have hb : a.val + t.val < n := by
      by_cases h : a.val = last <;> simp [h] at ht <;> omega
    refine ⟨⟨a.val + t.val, hb⟩, ?_⟩
    change min (a.val + t.val) last = a.val
    by_cases h : a.val = last <;> simp [h] at ht <;> omega
  left_inv b := by
    have hb := b.property
    apply Subtype.ext
    apply Fin.ext
    change a.val + (b.val.val - a.val) = b.val.val
    omega
  right_inv t := by
    apply Fin.ext
    change a.val + t.val - a.val = t.val
    omega

private def clampFiberEquiv (hn : last + 1 ≤ n) (y : Edge parts (last + 1)) :
    {x : Edge parts n // clamp x = y} ≃ (∀ j : Fin parts, Fin (if (y j).val = last then n - last else 1)) :=
  (show {x : Edge parts n // clamp x = y} ≃ (∀ j : Fin parts,
      {b : Fin n // min b.val last = (y j).val}) from
    { toFun := fun x j => ⟨x.val j, congrArg (fun z : Edge parts (last + 1) => (z j).val) x.property⟩
      invFun := fun f => ⟨fun j => (f j).val, funext (fun j => Fin.ext (f j).property)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => funext (fun _ => Subtype.ext rfl) }).trans
    (Equiv.piCongrRight (fun j => clampLevelEquiv hn (y j)))

/-- An edge of the trace has one factor of `n - last` for each top-level coordinate. -/
theorem card_clamp_fiber (hn : last + 1 ≤ n) (y : Edge parts (last + 1)) :
    (Finset.univ.filter (fun x : Edge parts n => clamp x = y)).card =
      (n - last) ^ (Finset.univ.filter (fun j : Fin parts => (y j).val = last)).card := by
  classical
  have hc : (Finset.univ.filter (fun x : Edge parts n => clamp x = y)).card =
      Fintype.card {x : Edge parts n // clamp x = y} := by
    symm
    exact Fintype.card_subtype (fun x : Edge parts n => clamp x = y)
  rw [hc, Fintype.card_congr (clampFiberEquiv hn y), Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← Finset.prod_filter, Finset.prod_const]

/-- Exact size of the saturated extension of a trace. -/
theorem card_clampExtension (hn : last + 1 ≤ n) (D : Finset (Edge parts (last + 1))) :
    (clampExtension (n := n) D).card =
      ∑ y ∈ D, (n - last) ^ (Finset.univ.filter (fun j : Fin parts => (y j).val = last)).card := by
  classical
  simp_rw [← card_clamp_fiber hn]
  have hf (y : Edge parts (last + 1)) (hy : y ∈ D) :
      ((clampExtension (n := n) D).filter (fun x => clamp x = y)) =
        Finset.univ.filter (fun x : Edge parts n => clamp x = y) := by
    ext x
    simp only [clampExtension, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hy, h⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := clamp) (t := D)]
  · exact Finset.sum_congr rfl (fun y hy => congrArg Finset.card (hf y hy))
  · intro x hx
    exact (Finset.mem_filter.mp hx).2

/-- A downset lies in the saturated extension of its trace. -/
theorem subset_clampExtension_trace (hn : last + 1 ≤ n) {A : Finset (Edge parts n)} (hd : Downset A) :
    A ⊆ clampExtension (trace hn A) := by
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, (mem_trace _ _ _).mpr (hd hx ?_)⟩
  intro j
  change min (x j).val last ≤ (x j).val
  exact min_le_left _ _

/-- The weighted size of the trace bounds the size of a downset. -/
theorem card_le_trace_weight (hn : last + 1 ≤ n) {A : Finset (Edge parts n)} (hd : Downset A) :
    A.card ≤ ∑ y ∈ trace hn A,
      (n - last) ^ (Finset.univ.filter (fun j : Fin parts => (y j).val = last)).card := by
  rw [← card_clampExtension hn]
  exact Finset.card_le_card (subset_clampExtension_trace hn hd)

/-- The trace is itself a downset in the three-level cube. -/
theorem downset_trace (hn : last + 1 ≤ n) {A : Finset (Edge parts n)} (h : Downset A) :
    Downset (trace hn A) := by
  intro x y hy hxy
  exact (mem_trace _ _ _).mpr (h ((mem_trace _ _ _).mp hy) hxy)

/-- Every ambient obstruction has a downset trace obstruction whose weighted
sizes dominate the original sizes, in the same colour order. -/
theorem ambient_trace_bridge (hn : last + 1 ≤ n) (F : Families (last + 1) parts n) (hF : ¬ Rainbow F) :
    ∃ D : Families (last + 1) parts (last + 1), (∀ i, Downset (D i)) ∧ ¬ Rainbow D ∧
      ∀ i, (F i).card ≤ ∑ y ∈ D i,
        (n - last) ^ (Finset.univ.filter (fun j : Fin parts => (y j).val = last)).card := by
  obtain ⟨G, hFG, hG⟩ := exists_downset_compression F
  refine ⟨fun i => trace hn (G i), fun i => downset_trace hn (hG i), ?_, ?_⟩
  · exact fun h => hFG.spec.2 hF ((rainbow_trace_iff hn G hG).mp h)
  · intro i
    rw [← hFG.spec.1 i]
    exact card_le_trace_weight hn (hG i)

/-- Extending an ideal under the clamp preserves its exact rainbow status. -/
theorem rainbow_clampExtension_iff (hn : last + 1 ≤ n)
    (D : Families (last + 1) parts (last + 1)) (hd : ∀ i, Downset (D i)) :
    Rainbow (fun i => clampExtension (n := n) (D i)) ↔ Rainbow D := by
  constructor
  · rintro ⟨e, he, hi⟩
    refine ⟨fun i j => rank (fun c => e c j) i, ?_, fun j => rank_injective _ (hi j)⟩
    intro i
    have hclamp : clamp (e i) ∈ D i := (Finset.mem_filter.mp (he i)).2
    apply hd i hclamp
    intro j
    change (rank (fun c => e c j) i).val ≤ min (e i j).val last
    exact le_min (cast_rank_le hn _ (hi j) i) (Nat.le_of_lt_succ (Fin.isLt _))
  · rintro ⟨e, he, hi⟩
    refine ⟨fun i => liftEdge hn (e i), ?_, ?_⟩
    · intro i
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hc : clamp (liftEdge hn (e i)) = e i := by
        funext j
        apply Fin.ext
        change min (e i j).val last = (e i j).val
        exact min_eq_left (Nat.le_of_lt_succ (e i j).isLt)
      simpa only [hc] using he i
    · intro j i k h
      exact hi j (Fin.castLE_injective hn h)

end RainbowParametric

#print axioms RainbowParametric.ambient_trace_bridge

#print axioms RainbowParametric.rainbow_clampExtension_iff
