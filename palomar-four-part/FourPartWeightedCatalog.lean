module

public import FourPartWeightedFast

@[expose] public section

namespace RainbowParametric.FourPartAtThree

instance : Inhabited ShrinkProof := ⟨.leaf⟩

def weightedImageAccepts (forest : Array (Mask × ShrinkProof)) (image : Mask)
    (caseId permCode : Nat) : Bool :=
  let p := witnessPerm permCode
  decide (caseId < forest.size) &&
    decide (∀ i j : Fin 4, p i = p j → i = j) &&
    (changeParts p (forest[caseId]!).1 == image)

theorem weightedImageAccepts_sound (forest : Array (Mask × ShrinkProof)) (image : Mask)
    (caseId permCode : Nat) (h : weightedImageAccepts forest image caseId permCode = true) :
    ∃ p : Fin 4 ≃ Fin 4, ∃ entry ∈ forest.toList, image = changeParts p entry.1 := by
  unfold weightedImageAccepts at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have hi : caseId < forest.size := of_decide_eq_true h.1.1
  have hp' : ∀ i j : Fin 4, witnessPerm permCode i = witnessPerm permCode j → i = j :=
    of_decide_eq_true h.1.2
  have hp : Function.Injective (witnessPerm permCode) := fun {i j} => hp' i j
  let p := Equiv.ofBijective (witnessPerm permCode)
    ⟨hp, Finite.surjective_of_injective hp⟩
  refine ⟨p, forest[caseId]!, ?_, (beq_iff_eq.mp h.2).symm⟩
  rw [getElem!_pos forest _ hi]
  exact Array.getElem_mem_toList _

theorem weightedCatalog_cover (n cutoff : Nat)
    (weight : Cell → Nat) (hw : weight = cellWeight n)
    (nodes : Array CoverNode) (permutationData : Array (Nat × Nat)) (forest : Array (Mask × ShrinkProof))
    (root : Nat) (hroot : root < nodes.size) (hr : (nodes[root]!).upperBound = full)
    (hchecks : ∀ i < nodes.size,
      nodeAccepts (scoreFast weight) (cutoff + 2*n^3+1) nodes i = true ∧
      weightedImageAccepts forest (nodes[i]!).witness (permutationData[i]!).1 (permutationData[i]!).2 = true)
    (C : Finset Cell) (hC : Down C) (hWeight : cutoff + 2*n^3 < ∑ x ∈ C, cellWeight n x) :
    ∃ p : Fin 4 ≃ Fin 4, ∃ entry ∈ forest.toList, toSet (changeParts p entry.1) ⊆ C := by
  have hsub : C ⊆ toSet (nodes[root]!).upperBound := by
    rw [hr, toSet_full]
    exact Finset.subset_univ _
  have hW : cutoff + 2*n^3 + 1 ≤ ∑ x ∈ C, weight x := by
    rw [hw]
    exact hWeight
  obtain ⟨j, hj, hcover⟩ := coverage_sound weight (scoreFast weight) (cutoff + 2*n^3+1)
    nodes (scoreFast_eq weight) (fun i hi => (hchecks i hi).1)
    C hC hW root hroot hsub
  obtain ⟨p, entry, hm, he⟩ := weightedImageAccepts_sound forest (nodes[j]!).witness
    (permutationData[j]!).1 (permutationData[j]!).2 (hchecks j hj).2
  exact ⟨p, entry, hm, he ▸ hcover⟩

end RainbowParametric.FourPartAtThree

#print axioms RainbowParametric.FourPartAtThree.weightedCatalog_cover
