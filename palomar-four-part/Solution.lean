module

public import FourPartAtThreeCertify
public import ThreeFourExactLarge

public section

namespace SharpRainbowMatching

/-- Every three families in four parts with successive sizes greater than
`c`, `c+n^3`, and `c+2*n^3` have a coordinatewise disjoint choice. -/
def fourPartCutoff (n c : ℕ) : Prop :=
  ∀ F : Fin 3 → Finset (Fin 4 → Fin n),
    (∀ i, c + i.val * n^3 < (F i).card) →
    ∃ e : Fin 3 → Fin 4 → Fin n, (∀ i, e i ∈ F i) ∧
      ∀ j, Function.Injective (fun i => e i j)

theorem exact_four_part_at_three :
    IsLeast {c : ℕ | fourPartCutoff 3 c} 18 :=
  RainbowParametric.FourPartAtThree.exact_at_three

theorem exact_four_part_from_thirty_eight (n : ℕ) (hn : 38 ≤ n) :
    IsLeast {c : ℕ | fourPartCutoff n c} (3*n^2-n-1) := by
  have h := RainbowParametric.three_four_exact_large n hn
  have hn3 : n ≠ 3 := by omega
  have hn4 : n ≠ 4 := by omega
  have hn5 : n ≠ 5 := by omega
  change IsLeast {c : ℕ | fourPartCutoff n c} (RainbowParametric.offsetThreeFour n) at h
  simpa only [RainbowParametric.offsetThreeFour, ite_eq_right hn3, ite_eq_right hn4,
    ite_eq_right hn5] using h

#print axioms exact_four_part_at_three
#print axioms exact_four_part_from_thirty_eight

end SharpRainbowMatching
