module

public import RainbowThresholdBridge
public import FiniteRecovery

@[expose] public section

namespace RainbowMatching

open FlagshipFinite

private theorem complete_coverage (t : ℕ) (ht : t ≤ 3) : Covers t := by
  interval_cases t
  · exact upper0
  · exact upper1
  · exact upper2
  · exact upper3

/-- Sharp minimum strict offset for the entire three-family, three-part slice. -/
theorem exact_three_family_three_part : ExactTarget :=
  exact_of_cover complete_coverage

end RainbowMatching

#print axioms RainbowMatching.exact_three_family_three_part
