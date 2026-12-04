module

public import FourPartWeightedCatalogChecksN38P0
public import FourPartWeightedCatalogChecksN38P1
public import FourPartWeightedCatalogChecksN38P2
public import FourPartWeightedCatalogChecksN38P3
public import FourPartWeightedCatalogChecksN38P4
public import FourPartWeightedCatalogChecksN38P5

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RainbowParametric.FourPartAtThree.N38

theorem all_batches (i : Fin 141) : acceptBatch i.val = true := by
  fin_cases i
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7
  · exact batch8
  · exact batch9
  · exact batch10
  · exact batch11
  · exact batch12
  · exact batch13
  · exact batch14
  · exact batch15
  · exact batch16
  · exact batch17
  · exact batch18
  · exact batch19
  · exact batch20
  · exact batch21
  · exact batch22
  · exact batch23
  · exact batch24
  · exact batch25
  · exact batch26
  · exact batch27
  · exact batch28
  · exact batch29
  · exact batch30
  · exact batch31
  · exact batch32
  · exact batch33
  · exact batch34
  · exact batch35
  · exact batch36
  · exact batch37
  · exact batch38
  · exact batch39
  · exact batch40
  · exact batch41
  · exact batch42
  · exact batch43
  · exact batch44
  · exact batch45
  · exact batch46
  · exact batch47
  · exact batch48
  · exact batch49
  · exact batch50
  · exact batch51
  · exact batch52
  · exact batch53
  · exact batch54
  · exact batch55
  · exact batch56
  · exact batch57
  · exact batch58
  · exact batch59
  · exact batch60
  · exact batch61
  · exact batch62
  · exact batch63
  · exact batch64
  · exact batch65
  · exact batch66
  · exact batch67
  · exact batch68
  · exact batch69
  · exact batch70
  · exact batch71
  · exact batch72
  · exact batch73
  · exact batch74
  · exact batch75
  · exact batch76
  · exact batch77
  · exact batch78
  · exact batch79
  · exact batch80
  · exact batch81
  · exact batch82
  · exact batch83
  · exact batch84
  · exact batch85
  · exact batch86
  · exact batch87
  · exact batch88
  · exact batch89
  · exact batch90
  · exact batch91
  · exact batch92
  · exact batch93
  · exact batch94
  · exact batch95
  · exact batch96
  · exact batch97
  · exact batch98
  · exact batch99
  · exact batch100
  · exact batch101
  · exact batch102
  · exact batch103
  · exact batch104
  · exact batch105
  · exact batch106
  · exact batch107
  · exact batch108
  · exact batch109
  · exact batch110
  · exact batch111
  · exact batch112
  · exact batch113
  · exact batch114
  · exact batch115
  · exact batch116
  · exact batch117
  · exact batch118
  · exact batch119
  · exact batch120
  · exact batch121
  · exact batch122
  · exact batch123
  · exact batch124
  · exact batch125
  · exact batch126
  · exact batch127
  · exact batch128
  · exact batch129
  · exact batch130
  · exact batch131
  · exact batch132
  · exact batch133
  · exact batch134
  · exact batch135
  · exact batch136
  · exact batch137
  · exact batch138
  · exact batch139
  · exact batch140

theorem all_nodes (i : Nat) (hi : i < nodes.size) :
    nodeAccepts (scoreFast weight) (cutoff+2*38^3+1) nodes i = true ∧
      weightedImageAccepts forest (nodes[i]!).witness (permutationData[i]!).1 (permutationData[i]!).2 = true := by
  have hs : nodes.size ≤ 141*12 := by decide +kernel
  let k : Fin 141 := ⟨i/12, by omega⟩
  have z := all_batches k
  unfold acceptBatch at z
  have y := List.all_eq_true.mp z (i % 12) (List.mem_range.mpr (by omega))
  have e : k.val * 12 + i % 12 = i := by dsimp [k]; omega
  rw [e, if_pos hi] at y
  exact (Bool.and_eq_true _ _).mp y

theorem traceExclusionN38 : TraceExclusion 2 4 38 cutoff := by
  apply weighted_exclusion_of_forest _ _ completeTable completeTableSound forest.toList ?_ all_accepted
  exact weightedCatalog_cover 38 cutoff weight weights_eq nodes permutationData forest root
    (by decide +kernel) (by decide +kernel) all_nodes

end RainbowParametric.FourPartAtThree.N38

#print axioms RainbowParametric.FourPartAtThree.N38.traceExclusionN38
