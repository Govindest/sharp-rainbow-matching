module

public import FourPartAtThreeCoverage
public import FourPartAtThreeData

@[expose] public section

namespace RainbowParametric.FourPartAtThree

def encoded (A : Finset (Edge 4 3)) : Finset Cell := A.map cellEquiv.symm.toEmbedding

theorem mem_encoded (A : Finset (Edge 4 3)) (x : Cell) :
    x ∈ encoded A ↔ tuple x ∈ A := by
  unfold encoded
  rw [Finset.mem_map]
  change (∃ y, y ∈ A ∧ code y = x) ↔ tuple x ∈ A
  constructor
  · rintro ⟨y,hy,hx⟩
    rwa [← hx, tuple_code]
  · intro hx
    exact ⟨_, hx, code_tuple x⟩

theorem down_encoded (A : Finset (Edge 4 3)) (h : Downset A) : Down (encoded A) := by
  intro x y hy hxy
  rw [mem_encoded] at hy ⊢
  exact h hy hxy

theorem noTriple_encoded (D : Families 3 4 3) (hn : ¬ Rainbow D) :
    NoTriple (encoded (D 0)) (encoded (D 1)) (encoded (D 2)) := by
  intro a ha b hb c hc hs
  rw [mem_encoded] at ha hb hc
  apply hn
  let e : Fin 3 → Edge 4 3 := ![tuple a, tuple b, tuple c]
  refine ⟨e, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro j x y h
    have ⟨h1,h2,h3⟩ := hs j
    fin_cases x <;> fin_cases y <;> simp [e, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3] at h ⊢

def witnessPerm (number : Nat) (j : Fin 4) : Fin 4 :=
  Fin.ofNat 4 (number / 4 ^ j.val)

def coverCase (data : List (Mask × List Nat)) (m : Mask) : Bool :=
  match coverageData.find? (fun entry => entry.1 == m) with
  | none => false
  | some (_,n) =>
    let p := witnessPerm n
    decide (∀ i j : Fin 4, p i = p j → i = j) &&
      data.any (fun entry => entry.1 == changeParts p m)

def coversUpSets (data : List (Mask × List Nat)) : Bool :=
  (upsetMasks 8).all (coverCase data)

theorem exists_coverCase {data : List (Mask × List Nat)} {m : Mask}
    (h : coverCase data m = true) :
    ∃ p : Fin 4 → Fin 4, Function.Injective p ∧
      ∃ entry ∈ data, entry.1 = changeParts p m := by
  unfold coverCase at h
  cases hdata : coverageData.find? (fun entry => entry.1 == m) with
  | none => simp [hdata] at h
  | some v =>
    obtain ⟨w,n⟩ := v
    simp only [hdata, Bool.and_eq_true] at h
    obtain ⟨entry, he, hmem⟩ := List.any_eq_true.mp h.2
    have hinj : ∀ i j : Fin 4, witnessPerm n i = witnessPerm n j → i = j :=
      of_decide_eq_true h.1
    exact ⟨witnessPerm n, fun {i j} hij => hinj i j hij, entry, he, beq_iff_eq.mp hmem⟩

def allReplay (data : List (Mask × List Nat)) : Bool :=
  data.all (fun entry => replay stored (~~~entry.1) entry.2 full full)

theorem atThree_of_checks (data : List (Mask × List Nat))
    (hSound : ∀ x b c, c ∈ toSet (stored x b) → ∃ a, pointwise a x ∧ separated a b c)
    (hCover : coversUpSets data = true) (hReplay : allReplay data = true) :
    TraceExclusion 2 4 3 18 := by
  intro D hd hsize
  by_contra hn
  have cardOf (i : Fin 3) : 18 + i.val * 27 < (encoded (D i)).card := by
    have hh := hsize i
    change 18 + i.val * 3^3 < weightedTrace (last := 2) 3 (D i) at hh
    simpa [weightedTrace, encoded] using hh
  have h0 := cardOf 0
  have h1 := cardOf 1
  have h2 := cardOf 2
  change 18 < (encoded (D 0)).card at h0
  change 45 < (encoded (D 1)).card at h1
  change 72 < (encoded (D 2)).card at h2
  obtain ⟨C,hCsub,hCcard,hCd⟩ := trim_down (encoded (D 2)) (down_encoded _ (hd 2)) 73 h2
  have hnoD := noTriple_encoded D hn
  have hnoC : NoTriple (encoded (D 0)) (encoded (D 1)) C :=
    fun a ha b hb c hc => hnoD a ha b hb c (hCsub hc)
  let E : Finset Cell := Cᶜ
  have hEsize : E.card = 8 := by
    change Cᶜ.card = 8
    simpa [Finset.card_compl, hCcard]
  have hEup : Up E := by
    intro a b ha hab
    change b ∈ Cᶜ
    apply Finset.mem_compl.mpr
    intro hb
    exact (Finset.mem_compl.mp ha) (hCd hb hab)
  let m := fromSet E
  have hmu : m ∈ upsetMasks 8 := by
    rw [← hEsize]
    exact fromSet_mem_upsetMasks E hEup
  obtain ⟨p,hp,entry,he,heq⟩ := exists_coverCase (List.all_eq_true.mp hCover m hmu)
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective p ⟨hp, Finite.surjective_of_injective hp⟩
  have hCMap : reindexFamily e C = toSet (~~~entry.1) := by
    have hCeq : C = toSet (~~~m) := by
      rw [toSet_complement, toSet_fromSet]
      simp [E]
    rw [hCeq, reindex_changeParts_compl, heq]
    rfl
  have hno := reindex_noTriple e hnoC
  rw [hCMap] at hno
  refine replay_sound stored hSound (~~~entry.1)
    (reindexFamily e (encoded (D 0))) (reindexFamily e (encoded (D 1)))
    (reindex_down e (down_encoded _ (hd 0)))
    ?_ ?_ hno entry.2 full full ?_ ?_ ?_
  · rw [reindex_card]; exact h0
  · rw [reindex_card]; exact h1
  · rw [toSet_full]; exact Finset.subset_univ _
  · rw [toSet_full]; exact Finset.subset_univ _
  · exact List.all_eq_true.mp hReplay entry he

end RainbowParametric.FourPartAtThree

#print axioms RainbowParametric.FourPartAtThree.atThree_of_checks
