module

public import FourPartWeightedExclusionN38
public import ThreeFourStabilization

@[expose] public section

namespace RainbowParametric

/-- The exact three-family, four-part offset for every size at least 38. -/
theorem three_four_exact_large (n : ℕ) (hn : 38 ≤ n) :
    IsLeast {c : ℕ | StrictCutoff 3 4 n c} (offsetThreeFour n) :=
  three_four_exact_of_38 FourPartAtThree.N38.traceExclusionN38 n hn

end RainbowParametric

#print axioms RainbowParametric.three_four_exact_large
