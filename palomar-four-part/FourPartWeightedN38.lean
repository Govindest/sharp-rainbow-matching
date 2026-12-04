module

public import FourPartWeightedFast
public import FourPartAtThreeFastCoverage
public import FourPartAtThreeTable

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RainbowParametric.FourPartAtThree

namespace N38
def weights : Array Nat := #[1, 1, 36, 1, 1, 36, 36, 36, 1296, 1, 1, 36, 1, 1, 36, 36, 36, 1296, 36, 36, 1296, 36, 36, 1296, 1296, 1296, 46656, 1, 1, 36, 1, 1, 36, 36, 36, 1296, 1, 1, 36, 1, 1, 36, 36, 36, 1296, 36, 36, 1296, 36, 36, 1296, 1296, 1296, 46656, 36, 36, 1296, 36, 36, 1296, 1296, 1296, 46656, 36, 36, 1296, 36, 36, 1296, 1296, 1296, 46656, 1296, 1296, 46656, 1296, 1296, 46656, 46656, 46656, 1679616]
def weight (i : Cell) : Nat := weights[i.val]!
def needA : Nat := 4294
def needB : Nat := 59166

def third0 : Mask := 33646851039754798891007
def p0 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 39 (.forceIn 1 (.exclude 12 (.exclude 46 (.forceIn 2 (.exclude 33 (.forceIn 9 (.exclude 3 (.forceIn 10 (.forceIn 11 (.forceIn 18 (.forceIn 19 (.exclude 28 .leaf)))))))))))))))))
theorem accepted0 : checkTree weight needA needB (forbiddenWith completeTable third0) p0 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third1 : Mask := 33646845964409125208063
def p1 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 39 (.forceIn 1 (.exclude 12 (.exclude 46 (.forceIn 2 (.forceIn 54 (.exclude 32 (.exclude 38 (.forceIn 3 (.exclude 58 (.exclude 64 (.split 6 (.forceIn 4 (.forceIn 5 (.exclude 10 .leaf))) (.exclude 10 (.forceIn 4 (.exclude 18 .leaf)))))))))))))))))))
theorem accepted1 : checkTree weight needA needB (forbiddenWith completeTable third1) p1 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third2 : Mask := 33130337156733536829439
def p2 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 39 (.forceIn 1 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 32 (.exclude 65 (.forceIn 3 (.exclude 36 (.forceIn 2 (.forceIn 6 (.split 18 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 10 (.forceIn 11 (.exclude 12 .leaf)))))) (.exclude 30 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.exclude 12 .leaf)))))))))))))))))))))
theorem accepted2 : checkTree weight needA needB (forbiddenWith completeTable third2) p2 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third3 : Mask := 33130342203491908321279
def p3 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 39 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 31 (.exclude 65 (.forceIn 3 (.exclude 37 (.exclude 55 (.forceIn 6 (.split 2 (.forceIn 4 (.forceIn 7 (.exclude 12 .leaf))) (.exclude 15 (.exclude 21 (.exclude 30 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.exclude 11 .leaf))))))))))))))))))))))
theorem accepted3 : checkTree weight needA needB (forbiddenWith completeTable third3) p3 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third4 : Mask := 33130337127046731268095
def p4 : ShrinkProof := (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 39 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 32 (.exclude 64 (.forceIn 3 (.exclude 38 (.split 30 (.forceIn 2 (.forceIn 18 (.split 36 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 10 (.forceIn 11 (.exclude 12 .leaf)))))) (.exclude 4 (.forceIn 10 (.exclude 12 .leaf)))))) (.exclude 10 (.forceIn 6 (.split 12 (.forceIn 4 (.forceIn 28 (.exclude 36 .leaf))) (.exclude 4 (.forceIn 15 (.forceIn 21 (.exclude 28 .leaf)))))))))))))))))))
theorem accepted4 : checkTree weight needA needB (forbiddenWith completeTable third4) p4 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third5 : Mask := 33130334588824205656063
def p5 : ShrinkProof := (.exclude 16 (.exclude 22 (.forceIn 27 (.exclude 13 (.exclude 34 (.exclude 39 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 31 (.exclude 64 (.forceIn 3 (.exclude 37 (.split 12 (.forceIn 54 (.split 30 (.forceIn 4 (.forceIn 7 (.forceIn 36 (.forceIn 45 (.exclude 63 .leaf))))) (.split 36 (.forceIn 4 (.forceIn 7 (.forceIn 33 (.exclude 57 .leaf)))) (.exclude 4 (.exclude 10 .leaf))))) (.split 30 (.forceIn 18 (.split 36 (.forceIn 4 (.forceIn 7 (.forceIn 15 (.exclude 21 .leaf)))) (.exclude 4 (.exclude 10 .leaf)))) (.exclude 4 (.exclude 10 (.forceIn 6 (.forceIn 15 (.forceIn 21 (.exclude 28 .leaf)))))))))))))))))))))
theorem accepted5 : checkTree weight needA needB (forbiddenWith completeTable third5) p5 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third6 : Mask := 14240868691980241076223
def p6 : ShrinkProof := (.forceIn 0 (.exclude 16 (.exclude 22 (.forceIn 27 (.exclude 14 (.exclude 34 (.exclude 39 (.forceIn 1 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 32 (.exclude 64 (.forceIn 3 (.exclude 36 (.forceIn 6 (.split 18 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 8 (.forceIn 12 (.exclude 13 (.exclude 15 .leaf))))))) (.exclude 13 (.exclude 30 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.exclude 12 .leaf)))))))))))))))))))))))
theorem accepted6 : checkTree weight needA needB (forbiddenWith completeTable third6) p6 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third7 : Mask := 5312646499843329490943
def p7 : ShrinkProof := (.forceIn 0 (.exclude 16 (.exclude 22 (.forceIn 27 (.exclude 13 (.exclude 34 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 7 (.exclude 31 (.forceIn 54 (.exclude 24 (.forceIn 1 (.exclude 6 (.forceIn 10 (.exclude 12 (.forceIn 18 (.forceIn 28 (.exclude 19 (.exclude 30 (.exclude 36 .leaf)))))))))))))))))))))))
theorem accepted7 : checkTree weight needA needB (forbiddenWith completeTable third7) p7 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third8 : Mask := 14240870631518752473087
def p8 : ShrinkProof := (.forceIn 0 (.exclude 16 (.exclude 22 (.forceIn 27 (.exclude 14 (.exclude 34 (.exclude 39 (.forceIn 1 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 30 (.exclude 64 (.forceIn 3 (.forceIn 18 (.exclude 37 (.split 6 (.forceIn 4 (.forceIn 5 (.forceIn 10 (.forceIn 12 (.forceIn 19 (.exclude 13 (.exclude 21 .leaf))))))) (.exclude 13 (.exclude 36 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 10 (.exclude 12 .leaf))))))))))))))))))))))))
theorem accepted8 : checkTree weight needA needB (forbiddenWith completeTable third8) p8 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third9 : Mask := 590280047760009854975
def p9 : ShrinkProof := (.forceIn 0 (.exclude 16 (.exclude 22 (.forceIn 27 (.exclude 13 (.exclude 34 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 4 (.forceIn 54 (.exclude 15 (.forceIn 1 (.exclude 3 (.forceIn 10 (.exclude 18 .leaf)))))))))))))))))
theorem accepted9 : checkTree weight needA needB (forbiddenWith completeTable third9) p9 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third10 : Mask := 4796137696565787623423
def p10 : ShrinkProof := (.forceIn 0 (.exclude 16 (.exclude 22 (.forceIn 27 (.exclude 34 (.exclude 40 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 31 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 55 (.forceIn 6 (.exclude 13 (.exclude 63 (.forceIn 1 (.forceIn 18 (.exclude 21 (.forceIn 4 (.forceIn 7 (.exclude 10 .leaf))))))))))))))))))))))))
theorem accepted10 : checkTree weight needA needB (forbiddenWith completeTable third10) p10 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third11 : Mask := 14203977174157658947583
def p11 : ShrinkProof := (.forceIn 0 (.exclude 16 (.exclude 22 (.forceIn 27 (.exclude 14 (.exclude 35 (.exclude 39 (.forceIn 1 (.exclude 21 (.exclude 46 (.forceIn 54 (.exclude 8 (.exclude 12 (.exclude 19 (.forceIn 3 (.exclude 9 (.forceIn 4 (.forceIn 5 (.forceIn 6 (.exclude 7 .leaf))))))))))))))))))))
theorem accepted11 : checkTree weight needA needB (forbiddenWith completeTable third11) p11 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third12 : Mask := 14757379892193131495423
def p12 : ShrinkProof := (.forceIn 0 (.exclude 14 (.exclude 22 (.forceIn 27 (.exclude 13 (.exclude 34 (.exclude 39 (.forceIn 1 (.exclude 12 (.exclude 46 (.forceIn 54 (.exclude 32 (.exclude 37 (.exclude 58 (.split 6 (.forceIn 4 (.forceIn 5 (.exclude 10 .leaf))) (.exclude 10 (.forceIn 4 (.exclude 18 .leaf))))))))))))))))))
theorem accepted12 : checkTree weight needA needB (forbiddenWith completeTable third12) p12 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third13 : Mask := 14240871084517543116799
def p13 : ShrinkProof := (.forceIn 0 (.exclude 14 (.exclude 22 (.forceIn 27 (.exclude 34 (.exclude 39 (.forceIn 1 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 32 (.exclude 64 (.forceIn 3 (.exclude 36 (.forceIn 6 (.split 18 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 8 (.forceIn 10 (.exclude 12 .leaf)))))) (.exclude 13 (.exclude 30 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.exclude 12 .leaf))))))))))))))))))))))
theorem accepted13 : checkTree weight needA needB (forbiddenWith completeTable third13) p13 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third14 : Mask := 14868060383023667871743
def p14 : ShrinkProof := (.forceIn 0 (.exclude 14 (.exclude 22 (.forceIn 27 (.exclude 32 (.exclude 39 (.forceIn 1 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 64 (.forceIn 3 (.exclude 36 (.forceIn 6 (.split 18 (.forceIn 4 (.forceIn 5 (.forceIn 8 (.exclude 11 (.forceIn 12 (.exclude 10 (.exclude 15 .leaf))))))) (.exclude 8 (.exclude 13 (.exclude 28 (.forceIn 4 (.forceIn 5 (.exclude 10 .leaf)))))))))))))))))))))
theorem accepted14 : checkTree weight needA needB (forbiddenWith completeTable third14) p14 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third15 : Mask := 33789808227647555108863
def p15 : ShrinkProof := (.exclude 14 (.exclude 16 (.forceIn 27 (.exclude 22 (.exclude 31 (.forceIn 9 (.exclude 39 (.exclude 46 (.exclude 64 (.forceIn 3 (.exclude 38 (.split 4 (.forceIn 18 (.forceIn 54 (.split 36 (.forceIn 10 (.forceIn 11 (.forceIn 12 (.forceIn 15 (.forceIn 19 (.exclude 21 .leaf)))))) (.split 30 (.forceIn 10 (.exclude 12 .leaf)) (.exclude 10 (.forceIn 12 (.exclude 15 .leaf))))))) (.exclude 36 (.forceIn 2 (.forceIn 6 (.split 30 (.forceIn 10 (.forceIn 12 (.exclude 8 (.forceIn 11 (.exclude 5 (.forceIn 7 (.exclude 13 .leaf))))))) (.exclude 10 (.forceIn 5 (.forceIn 7 (.exclude 12 .leaf))))))))))))))))))))
theorem accepted15 : checkTree weight needA needB (forbiddenWith completeTable third15) p15 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third16 : Mask := 5460221016482470952959
def p16 : ShrinkProof := (.exclude 13 (.forceIn 27 (.exclude 31 (.forceIn 9 (.exclude 46 (.exclude 48 (.exclude 64 (.exclude 66 (.split 36 (.split 4 (.forceIn 10 (.forceIn 11 (.forceIn 12 (.forceIn 18 (.forceIn 19 (.exclude 21 .leaf)))))) (.split 19 (.forceIn 12 (.exclude 28 .leaf)) (.exclude 12 (.forceIn 5 (.exclude 11 .leaf))))) (.exclude 4 (.forceIn 18 (.exclude 37 (.exclude 39 (.split 19 (.forceIn 12 (.exclude 10 (.forceIn 21 (.exclude 28 .leaf)))) (.exclude 12 (.exclude 30 .leaf))))))))))))))))
theorem accepted16 : checkTree weight needA needB (forbiddenWith completeTable third16) p16 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third17 : Mask := 14240871195568217522175
def p17 : ShrinkProof := (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 39 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 32 (.exclude 64 (.forceIn 3 (.split 36 (.forceIn 6 (.split 30 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 10 (.forceIn 11 (.exclude 12 .leaf)))))) (.exclude 10 (.forceIn 4 (.exclude 12 .leaf))))) (.exclude 4 (.forceIn 18 (.exclude 37 (.split 12 (.forceIn 10 (.forceIn 19 (.exclude 30 .leaf))) (.exclude 10 (.forceIn 15 (.forceIn 21 (.exclude 28 .leaf)))))))))))))))))))
theorem accepted17 : checkTree weight needA needB (forbiddenWith completeTable third17) p17 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third18 : Mask := 14868060494074342277119
def p18 : ShrinkProof := (.exclude 13 (.forceIn 27 (.exclude 32 (.exclude 39 (.forceIn 1 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 64 (.forceIn 3 (.split 28 (.forceIn 6 (.forceIn 18 (.split 36 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 10 (.forceIn 11 (.exclude 12 .leaf)))))) (.exclude 4 (.forceIn 10 (.exclude 12 .leaf)))))) (.exclude 12 (.forceIn 54 (.exclude 37 (.split 30 (.forceIn 4 (.forceIn 5 (.exclude 10 .leaf))) (.exclude 10 (.forceIn 4 (.exclude 36 .leaf))))))))))))))))))
theorem accepted18 : checkTree weight needA needB (forbiddenWith completeTable third18) p18 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third19 : Mask := 33789231766929611423743
def p19 : ShrinkProof := (.exclude 13 (.forceIn 27 (.exclude 31 (.forceIn 9 (.exclude 39 (.exclude 47 (.exclude 64 (.forceIn 3 (.exclude 38 (.exclude 46 (.split 30 (.forceIn 2 (.forceIn 18 (.split 4 (.forceIn 6 (.forceIn 10 (.forceIn 12 (.exclude 28 .leaf)))) (.exclude 36 (.forceIn 5 (.forceIn 6 (.forceIn 7 (.forceIn 10 (.forceIn 11 (.exclude 12 .leaf)))))))))) (.exclude 10 (.forceIn 6 (.split 4 (.forceIn 12 (.forceIn 15 (.forceIn 21 (.exclude 28 .leaf)))) (.exclude 12 (.forceIn 5 (.forceIn 7 (.exclude 28 .leaf))))))))))))))))))
theorem accepted19 : checkTree weight needA needB (forbiddenWith completeTable third19) p19 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third20 : Mask := 5312647067191329423359
def p20 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 64 (.exclude 66 (.forceIn 1 (.exclude 12 (.forceIn 54 (.exclude 37 (.split 6 (.forceIn 4 (.forceIn 5 (.exclude 10 .leaf))) (.exclude 10 (.forceIn 4 (.exclude 18 (.forceIn 5 (.forceIn 7 (.exclude 28 .leaf)))))))))))))))))))))
theorem accepted20 : checkTree weight needA needB (forbiddenWith completeTable third20) p20 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third21 : Mask := 590280610709963276287
def p21 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 64 (.forceIn 3 (.exclude 10 (.forceIn 6 (.exclude 45 (.forceIn 1 (.exclude 12 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.exclude 18 (.forceIn 28 (.forceIn 31 (.exclude 33 .leaf))))))))))))))))))))))
theorem accepted21 : checkTree weight needA needB (forbiddenWith completeTable third21) p21 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third22 : Mask := 737854563299639689215
def p22 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 31 (.forceIn 9 (.exclude 46 (.exclude 48 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 66 (.forceIn 1 (.exclude 36 (.split 18 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 10 (.forceIn 11 (.exclude 28 .leaf)))))) (.exclude 8 (.exclude 28 (.forceIn 4 (.forceIn 5 (.exclude 7 .leaf)))))))))))))))))))
theorem accepted22 : checkTree weight needA needB (forbiddenWith completeTable third22) p22 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third23 : Mask := 4796138259515741044735
def p23 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 66 (.forceIn 1 (.exclude 36 (.split 18 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 8 (.exclude 15 (.forceIn 10 (.forceIn 11 (.exclude 12 (.exclude 30 .leaf))))))))) (.exclude 30 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.exclude 12 .leaf))))))))))))))))))))
theorem accepted23 : checkTree weight needA needB (forbiddenWith completeTable third23) p23 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third24 : Mask := 14203977737107612368895
def p24 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 35 (.exclude 39 (.forceIn 1 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 32 (.exclude 64 (.forceIn 3 (.exclude 36 (.forceIn 6 (.split 18 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 8 (.exclude 12 (.forceIn 10 (.forceIn 11 (.exclude 30 .leaf)))))))) (.exclude 30 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 10 (.exclude 12 .leaf)))))))))))))))))))))
theorem accepted24 : checkTree weight needA needB (forbiddenWith completeTable third24) p24 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third25 : Mask := 590282273171544473599
def p25 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 4 (.forceIn 54 (.exclude 19 (.exclude 24 (.forceIn 1 (.exclude 6 (.forceIn 10 (.forceIn 11 (.exclude 12 (.forceIn 18 (.exclude 28 .leaf)))))))))))))))))))
theorem accepted25 : checkTree weight needA needB (forbiddenWith completeTable third25) p25 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third26 : Mask := 737856225761220886527
def p26 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 31 (.forceIn 9 (.exclude 46 (.exclude 48 (.exclude 64 (.exclude 66 (.forceIn 1 (.exclude 30 (.forceIn 18 (.exclude 37 (.split 6 (.forceIn 4 (.forceIn 5 (.forceIn 10 (.forceIn 11 (.exclude 19 .leaf))))) (.exclude 19 (.forceIn 4 (.forceIn 12 (.exclude 24 (.forceIn 7 (.exclude 10 (.exclude 15 .leaf)))))))))))))))))))))
theorem accepted26 : checkTree weight needA needB (forbiddenWith completeTable third26) p26 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third27 : Mask := 4796139921977322242047
def p27 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 31 (.exclude 64 (.exclude 66 (.forceIn 1 (.exclude 30 (.forceIn 18 (.exclude 37 (.split 6 (.forceIn 4 (.forceIn 5 (.forceIn 10 (.forceIn 11 (.forceIn 12 (.exclude 19 .leaf)))))) (.exclude 36 (.forceIn 4 (.forceIn 7 (.forceIn 10 (.exclude 11 .leaf)))))))))))))))))))))
theorem accepted27 : checkTree weight needA needB (forbiddenWith completeTable third27) p27 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third28 : Mask := 14203979399569193566207
def p28 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 35 (.exclude 39 (.forceIn 1 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 30 (.exclude 64 (.forceIn 3 (.forceIn 18 (.exclude 37 (.split 6 (.forceIn 4 (.forceIn 5 (.forceIn 10 (.forceIn 11 (.exclude 12 .leaf))))) (.exclude 36 (.forceIn 5 (.forceIn 7 (.exclude 10 .leaf)))))))))))))))))))
theorem accepted28 : checkTree weight needA needB (forbiddenWith completeTable third28) p28 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third29 : Mask := 73773465495956094975
def p29 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 46 (.exclude 48 (.exclude 58 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 66 (.forceIn 1 (.exclude 21 (.exclude 36 (.forceIn 4 (.forceIn 6 (.exclude 19 (.forceIn 7 (.exclude 15 (.forceIn 30 (.exclude 9 (.forceIn 31 (.forceIn 33 (.forceIn 34 (.exclude 54 .leaf))))))))))))))))))))))))
theorem accepted29 : checkTree weight needA needB (forbiddenWith completeTable third29) p29 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third30 : Mask := 4740799716144472653823
def p30 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 46 (.exclude 48 (.exclude 58 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 66 (.forceIn 1 (.exclude 36 (.forceIn 6 (.exclude 55 (.forceIn 4 (.forceIn 9 (.exclude 19 (.forceIn 5 (.forceIn 7 (.forceIn 8 (.exclude 11 (.exclude 15 (.forceIn 18 (.exclude 10 (.forceIn 12 (.exclude 21 (.exclude 31 .leaf)))))))))))))))))))))))))))
theorem accepted30 : checkTree weight needA needB (forbiddenWith completeTable third30) p30 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third31 : Mask := 14868065429507161456639
def p31 : ShrinkProof := (.forceIn 0 (.exclude 14 (.exclude 22 (.forceIn 27 (.exclude 32 (.exclude 39 (.forceIn 1 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 31 (.exclude 64 (.forceIn 3 (.exclude 28 (.forceIn 6 (.forceIn 18 (.split 2 (.forceIn 4 (.forceIn 10 (.forceIn 12 (.forceIn 15 (.exclude 19 (.forceIn 13 (.exclude 21 .leaf))))))) (.exclude 13 (.exclude 30 (.forceIn 4 (.forceIn 5 (.forceIn 10 (.exclude 11 .leaf)))))))))))))))))))))))
theorem accepted31 : checkTree weight needA needB (forbiddenWith completeTable third31) p31 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third32 : Mask := 14240876131275914608639
def p32 : ShrinkProof := (.forceIn 0 (.exclude 14 (.exclude 22 (.forceIn 27 (.exclude 34 (.exclude 39 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 31 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 55 (.forceIn 6 (.forceIn 18 (.split 2 (.forceIn 4 (.forceIn 7 (.forceIn 12 (.forceIn 15 (.exclude 19 (.forceIn 13 (.exclude 21 .leaf))))))) (.exclude 13 (.exclude 21 (.exclude 30 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.forceIn 8 (.exclude 11 .leaf)))))))))))))))))))))))))
theorem accepted32 : checkTree weight needA needB (forbiddenWith completeTable third32) p32 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third33 : Mask := 5312652001799514882047
def p33 : ShrinkProof := (.forceIn 0 (.exclude 14 (.exclude 22 (.forceIn 27 (.exclude 13 (.exclude 34 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 4 (.forceIn 54 (.exclude 11 (.forceIn 3 (.exclude 1 (.forceIn 6 (.forceIn 12 (.exclude 18 .leaf))))))))))))))))))
theorem accepted33 : checkTree weight needA needB (forbiddenWith completeTable third33) p33 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third34 : Mask := 590285536522055712767
def p34 : ShrinkProof := (.forceIn 0 (.exclude 14 (.exclude 22 (.forceIn 27 (.exclude 13 (.exclude 34 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 4 (.forceIn 54 (.exclude 11 (.forceIn 3 (.exclude 1 (.forceIn 6 (.forceIn 12 (.exclude 18 .leaf))))))))))))))))))
theorem accepted34 : checkTree weight needA needB (forbiddenWith completeTable third34) p34 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third35 : Mask := 4796143185327833481215
def p35 : ShrinkProof := (.forceIn 0 (.exclude 14 (.exclude 22 (.forceIn 27 (.exclude 34 (.exclude 40 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 31 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 55 (.exclude 63 (.forceIn 1 (.forceIn 2 (.exclude 13 (.forceIn 18 (.exclude 21 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.exclude 11 .leaf)))))))))))))))))))))))))
theorem accepted35 : checkTree weight needA needB (forbiddenWith completeTable third35) p35 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third36 : Mask := 14203982662919704805375
def p36 : ShrinkProof := (.forceIn 0 (.exclude 14 (.exclude 22 (.forceIn 27 (.exclude 35 (.exclude 39 (.forceIn 1 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 30 (.forceIn 2 (.exclude 13 (.exclude 21 (.forceIn 10 (.forceIn 36 (.exclude 3 (.forceIn 11 (.forceIn 18 (.forceIn 19 (.exclude 37 .leaf)))))))))))))))))))))
theorem accepted36 : checkTree weight needA needB (forbiddenWith completeTable third36) p36 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third37 : Mask := 4796143306274112536575
def p37 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 31 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 55 (.exclude 66 (.forceIn 18 (.exclude 39 (.split 2 (.forceIn 4 (.forceIn 7 (.forceIn 12 (.forceIn 15 (.exclude 19 .leaf))))) (.exclude 21 (.exclude 30 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.exclude 11 .leaf)))))))))))))))))))))))
theorem accepted37 : checkTree weight needA needB (forbiddenWith completeTable third37) p37 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third38 : Mask := 14203982783865983860735
def p38 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 35 (.exclude 39 (.exclude 46 (.exclude 58 (.forceIn 9 (.exclude 31 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 55 (.forceIn 6 (.forceIn 18 (.split 2 (.forceIn 4 (.forceIn 7 (.forceIn 10 (.exclude 12 .leaf)))) (.exclude 24 (.exclude 30 (.forceIn 5 (.forceIn 8 (.exclude 11 .leaf)))))))))))))))))))))
theorem accepted38 : checkTree weight needA needB (forbiddenWith completeTable third38) p38 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third39 : Mask := 590285659667358023679
def p39 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 34 (.exclude 46 (.exclude 48 (.exclude 58 (.forceIn 9 (.exclude 4 (.forceIn 54 (.exclude 11 (.forceIn 3 (.exclude 1 (.forceIn 6 (.forceIn 12 (.forceIn 15 (.exclude 18 .leaf)))))))))))))))))
theorem accepted39 : checkTree weight needA needB (forbiddenWith completeTable third39) p39 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third40 : Mask := 73776843195676622847
def p40 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 46 (.exclude 48 (.exclude 58 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 55 (.forceIn 6 (.forceIn 9 (.exclude 31 (.exclude 63 (.forceIn 1 (.forceIn 2 (.forceIn 18 (.exclude 21 (.forceIn 4 (.forceIn 5 (.forceIn 7 (.exclude 11 .leaf))))))))))))))))))))))
theorem accepted40 : checkTree weight needA needB (forbiddenWith completeTable third40) p40 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third41 : Mask := 73777951503397421055
def p41 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 46 (.exclude 48 (.exclude 58 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 66 (.forceIn 1 (.exclude 36 (.forceIn 2 (.forceIn 6 (.exclude 21 (.forceIn 4 (.forceIn 30 (.exclude 9 (.forceIn 5 (.forceIn 7 (.forceIn 31 (.forceIn 33 (.forceIn 34 (.exclude 54 .leaf))))))))))))))))))))))))
theorem accepted41 : checkTree weight needA needB (forbiddenWith completeTable third41) p41 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third42 : Mask := 4740804202151913979903
def p42 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 46 (.exclude 48 (.exclude 58 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 66 (.forceIn 1 (.exclude 36 (.forceIn 2 (.forceIn 6 (.exclude 55 (.forceIn 4 (.forceIn 9 (.exclude 31 (.forceIn 10 (.exclude 12 .leaf))))))))))))))))))))
theorem accepted42 : checkTree weight needA needB (forbiddenWith completeTable third42) p42 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third43 : Mask := 9214364837600034815
def p43 : ShrinkProof := (.forceIn 0 (.exclude 13 (.forceIn 27 (.exclude 46 (.exclude 48 (.exclude 58 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 55 (.forceIn 6 (.forceIn 9 (.exclude 57 (.forceIn 1 (.forceIn 2 (.forceIn 18 (.exclude 36 (.forceIn 4 (.forceIn 5 (.exclude 10 (.exclude 12 .leaf)))))))))))))))))))))
theorem accepted43 : checkTree weight needA needB (forbiddenWith completeTable third43) p43 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third44 : Mask := 4611686018427387903
def p44 : ShrinkProof := (.forceIn 0 (.exclude 13 (.exclude 46 (.exclude 48 (.exclude 58 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 55 (.forceIn 9 (.exclude 57 (.forceIn 1 (.forceIn 18 (.exclude 36 (.forceIn 4 (.exclude 11 (.forceIn 12 (.exclude 10 (.exclude 15 .leaf)))))))))))))))))))
theorem accepted44 : checkTree weight needA needB (forbiddenWith completeTable third44) p44 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third45 : Mask := 66869447267197124607
def p45 : ShrinkProof := (.forceIn 0 (.exclude 13 (.exclude 46 (.exclude 51 (.exclude 58 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 55 (.forceIn 9 (.exclude 31 (.exclude 57 (.forceIn 1 (.forceIn 6 (.forceIn 18 (.exclude 24 (.forceIn 4 (.forceIn 7 (.exclude 10 .leaf)))))))))))))))))))
theorem accepted45 : checkTree weight needA needB (forbiddenWith completeTable third45) p45 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third46 : Mask := 68598829524107395071
def p46 : ShrinkProof := (.forceIn 0 (.exclude 13 (.exclude 47 (.exclude 48 (.exclude 58 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 55 (.forceIn 6 (.forceIn 9 (.exclude 31 (.exclude 57 (.forceIn 1 (.forceIn 18 (.exclude 21 (.forceIn 4 (.forceIn 7 (.exclude 10 .leaf)))))))))))))))))))
theorem accepted46 : checkTree weight needA needB (forbiddenWith completeTable third46) p46 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third47 : Mask := 582225359826457722879
def p47 : ShrinkProof := (.forceIn 0 (.exclude 16 (.exclude 22 (.forceIn 27 (.exclude 13 (.exclude 34 (.exclude 46 (.exclude 51 (.exclude 58 (.forceIn 9 (.exclude 4 (.forceIn 54 (.exclude 10 (.forceIn 3 (.exclude 1 (.forceIn 6 (.exclude 12 .leaf)))))))))))))))))
theorem accepted47 : checkTree weight needA needB (forbiddenWith completeTable third47) p47 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third48 : Mask := 730087542792285847551
def p48 : ShrinkProof := (.forceIn 0 (.exclude 13 (.exclude 31 (.forceIn 9 (.exclude 47 (.exclude 51 (.exclude 55 (.forceIn 3 (.exclude 28 (.exclude 57 (.forceIn 1 (.forceIn 2 (.forceIn 12 (.exclude 8 (.forceIn 10 (.exclude 4 (.exclude 19 .leaf)))))))))))))))))
theorem accepted48 : checkTree weight needA needB (forbiddenWith completeTable third48) p48 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

def third49 : Mask := 4733895697915713683455
def p49 : ShrinkProof := (.forceIn 0 (.exclude 13 (.exclude 46 (.exclude 51 (.exclude 58 (.exclude 64 (.forceIn 3 (.exclude 37 (.exclude 55 (.forceIn 9 (.exclude 31 (.exclude 57 (.forceIn 1 (.forceIn 18 (.exclude 36 (.forceIn 4 (.forceIn 7 (.forceIn 8 (.exclude 10 .leaf)))))))))))))))))))
theorem accepted49 : checkTree weight needA needB (forbiddenWith completeTable third49) p49 full full = true := by
  rw [← checkFast_eq]
  decide +kernel

end N38
end RainbowParametric.FourPartAtThree
#print axioms RainbowParametric.FourPartAtThree.N38.accepted0
