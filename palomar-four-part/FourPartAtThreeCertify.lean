module

public import FourPartAtThreeComputed
public import FourPartAtThreeTable

@[expose] public section

namespace RainbowParametric.FourPartAtThree

/-- The kernel-checked upper cutoff for three families, four parts, and side three. -/
theorem traceExclusion_at_three : TraceExclusion 2 4 3 18 :=
  atThree_of_checks certificate stored_sound covers_certificate replays_certificate

/-- The kernel-checked exact value at the smallest side in four parts. -/
theorem exact_at_three : IsLeast {c : ℕ | StrictCutoff 3 4 3 c} 18 :=
  exact_of_traceExclusion (by decide) traceExclusion_at_three threeFour_lower_3

end RainbowParametric.FourPartAtThree

#print axioms RainbowParametric.FourPartAtThree.traceExclusion_at_three
#print axioms RainbowParametric.FourPartAtThree.exact_at_three
