module

public import Mathlib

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
    IsLeast {c : ℕ | fourPartCutoff 3 c} 18 := by
  sorry

theorem exact_four_part_from_thirty_eight (n : ℕ) (hn : 38 ≤ n) :
    IsLeast {c : ℕ | fourPartCutoff n c} (3*n^2-n-1) := by
  sorry

end SharpRainbowMatching
