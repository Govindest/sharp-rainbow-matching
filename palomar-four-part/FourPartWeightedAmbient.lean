module

public import FourPartWeightedCoverage
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace RainbowParametric.FourPartAtThree

def cellWeight (n : Nat) (i : Cell) : Nat :=
  (n - 2) ^ (Finset.univ.filter (fun j => (tuple i j).val = 2)).card

theorem weight_encoded (n : Nat) (A : Finset (Edge 4 3)) :
    (∑ i ∈ encoded A, cellWeight n i) = weightedTrace (last := 2) n A := by
  unfold encoded weightedTrace
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  change (n-2) ^ (Finset.univ.filter (fun j => (tuple (code a) j).val = 2)).card = _
  rw [tuple_code]

theorem cellWeight_reindex (n : Nat) (p : Fin 4 ≃ Fin 4) (x : Cell) :
    cellWeight n (reindexCell p x) = cellWeight n x := by
  unfold cellWeight
  change (n - 2) ^ (Finset.univ.filter
    (fun j => (tuple (code (tuple x ∘ p)) j).val = 2)).card = _
  rw [tuple_code]
  suffices hh : (Finset.univ.filter (fun j => (tuple x (p j)).val = 2)).card =
      (Finset.univ.filter (fun j => (tuple x j).val = 2)).card by
    exact congrArg ((n - 2) ^ ·) hh
  rw [← Finset.card_map p.toEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨i,h,he⟩ => he ▸ h, fun h => ⟨p.symm j, by simpa using h, by simp⟩⟩

theorem weight_reindexFamily (n : Nat) (p : Fin 4 ≃ Fin 4) (A : Finset Cell) :
    (∑ x ∈ reindexFamily p A, cellWeight n x) = ∑ x ∈ A, cellWeight n x := by
  unfold reindexFamily
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl (fun x _ => cellWeight_reindex n p.symm x)

theorem original_subset_reindex (p : Fin 4 ≃ Fin 4) {m : Mask} {C : Finset Cell}
    (h : toSet (changeParts p m) ⊆ C) :
    toSet m ⊆ reindexFamily p.symm C := by
  intro a ha
  rw [mem_reindexFamily]
  apply h
  rw [mem_changeParts, tuple_code]
  rw [show (tuple a ∘ p.symm) ∘ p = tuple a by funext j; simp, code_tuple]
  exact ha

/-- The checked weighted forests decide the mathematical exclusion once
the checked catalog covers every third trace. -/
theorem weighted_exclusion_of_forest (n cutoff : Nat)
    (tab : Cell → Cell → Mask)
    (htab : ∀ x b c, c ∈ toSet (tab x b) → ∃ a, pointwise a x ∧ separated a b c)
    (forest : List (Mask × ShrinkProof))
    (hcover : ∀ C : Finset Cell, Down C → cutoff + 2*n^3 < ∑ x ∈ C, cellWeight n x →
      ∃ p : Fin 4 ≃ Fin 4, ∃ entry ∈ forest, toSet (changeParts p entry.1) ⊆ C)
    (hforest : ∀ entry ∈ forest,
      checkTree (cellWeight n) (cutoff + 1) (cutoff + n^3 + 1)
        (forbiddenWith tab entry.1) entry.2 full full = true) :
    TraceExclusion 2 4 n cutoff := by
  intro D hd hs
  by_contra hr
  have hval (i : Fin 3) : cutoff + i.val * n^3 < ∑ x ∈ encoded (D i), cellWeight n x := by
    rw [weight_encoded]
    exact hs i
  have size2 := hval 2
  change cutoff + 2*n^3 < ∑ x ∈ encoded (D 2), cellWeight n x at size2
  obtain ⟨p, entry, hm, hsub⟩ := hcover (encoded (D 2)) (down_encoded _ (hd 2)) size2
  let u := reindexFamily p.symm (encoded (D 0))
  let v := reindexFamily p.symm (encoded (D 1))
  have hNo : NoTriple u v (toSet entry.1) := by
    have hperm := reindex_noTriple p.symm (noTriple_encoded D hr)
    intro a ha b hb c hc
    exact hperm a ha b hb c (original_subset_reindex p hsub hc)
  refine noTriple_impossible_of_tree (cellWeight n) _ _ tab htab entry.1 u v
    (reindex_down p.symm (down_encoded _ (hd 0))) ?_ ?_ hNo entry.2 full full ?_ ?_
    (hforest entry hm)
  · dsimp [u]
    rw [weight_reindexFamily]
    have hh := hval 0
    simpa using hh
  · dsimp [v]
    rw [weight_reindexFamily]
    have hh := hval 1
    simpa using hh
  · rw [toSet_full]; exact Finset.subset_univ _
  · rw [toSet_full]; exact Finset.subset_univ _

end RainbowParametric.FourPartAtThree

#print axioms RainbowParametric.FourPartAtThree.weighted_exclusion_of_forest
