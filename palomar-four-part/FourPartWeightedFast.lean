module

public import FourPartWeightedAmbient
public import FourPartWeightedCompleteTable

@[expose] public section

namespace RainbowParametric.FourPartAtThree

def scoreFast (weight : Cell → Nat) (m : Mask) : Nat :=
  ((List.finRange 81).map (fun i => if select m i then weight i else 0)).sum

theorem scoreFast_eq (weight : Cell → Nat) (m : Mask) :
    scoreFast weight m = maskWeight weight m := by
  unfold scoreFast maskWeight toSet
  rw [Finset.sum_filter, ← List.toFinset_finRange 81,
      List.sum_toFinset _ (List.nodup_finRange 81)]

def checkFast (weight : Cell → Nat) (neededA neededB : Nat)
    (bad : Cell → Mask) : ShrinkProof → Mask → Mask → Bool
  | .leaf, U, V =>
    decide (scoreFast weight U < neededA ∨ scoreFast weight V < neededB)
  | .exclude x next, U, V =>
    decide (scoreFast weight (V &&& ~~~(bad x)) < neededB) &&
      checkFast weight neededA neededB bad next (U &&& ~~~(upperFast x)) V
  | .forceIn x next, U, V =>
    decide (scoreFast weight (U &&& ~~~(upperFast x)) < neededA) &&
      checkFast weight neededA neededB bad next U (V &&& ~~~(bad x))
  | .split x absent present, U, V =>
    checkFast weight neededA neededB bad absent (U &&& ~~~(upperFast x)) V &&
      checkFast weight neededA neededB bad present U (V &&& ~~~(bad x))

theorem checkFast_eq (weight : Cell → Nat) (neededA neededB : Nat)
    (bad : Cell → Mask) (prf : ShrinkProof) (U V : Mask) :
    checkFast weight neededA neededB bad prf U V =
      checkTree weight neededA neededB bad prf U V := by
  induction prf generalizing U V with
  | leaf => simp [checkFast, checkTree, scoreFast_eq]
  | exclude x t ih => simp [checkFast, checkTree, scoreFast_eq, upperFast_eq, ih]
  | forceIn x t ih => simp [checkFast, checkTree, scoreFast_eq, upperFast_eq, ih]
  | split x t s ih1 ih2 => simp [checkFast, checkTree, upperFast_eq, ih1, ih2]

end RainbowParametric.FourPartAtThree

#print axioms RainbowParametric.FourPartAtThree.checkFast_eq
