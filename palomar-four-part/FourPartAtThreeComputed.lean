module

public import FourPartAtThreeExact
public import FourPartAtThreeFastCoverage

@[expose] public section

namespace RainbowParametric.FourPartAtThree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem covers_certificate : coversUpSets certificate = true := by
  unfold coversUpSets
  rw [← upsetMasksFast_eq]
  decide +kernel

theorem replays_certificate : allReplay certificate = true := by
  decide +kernel

end RainbowParametric.FourPartAtThree
