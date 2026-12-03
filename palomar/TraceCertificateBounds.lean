module

public import Mathlib

@[expose] public section

namespace MathLab.RainbowMatching

/-- Counts in the trace, grouped by the number of coordinates at level three. -/
def extensionSize (a b c d n : ℤ) : ℤ :=
  a + b * (n - 2) + c * (n - 2)^2 + d * (n - 2)^3

/-- Role `r` has threshold `3*n-2 + r*n^2` in the strict convention. The
four hypotheses are the coefficient comparisons after putting `t = n-5`. -/
theorem extensionSize_le_cutoff
    (a b c d r n : ℤ) (hn : 5 ≤ n)
    (h0 : a + 3*b + 9*c + 27*d ≤ 13 + 25*r)
    (h1 : b + 6*c + 27*d ≤ 3 + 10*r)
    (h2 : c + 9*d ≤ r) (h3 : d ≤ 0) :
    extensionSize a b c d n ≤ 3*n - 2 + r*n^2 := by
  have ht : 0 ≤ n - 5 := by omega
  have q1 := mul_nonpos_of_nonpos_of_nonneg
    (show b + 6*c + 27*d - (3 + 10*r) ≤ 0 by omega) ht
  have q2 := mul_nonpos_of_nonpos_of_nonneg
    (show c + 9*d - r ≤ 0 by omega) (pow_nonneg ht 2)
  have q3 := mul_nonpos_of_nonpos_of_nonneg h3 (pow_nonneg ht 3)
  apply sub_nonpos.mp
  calc
    extensionSize a b c d n - (3*n - 2 + r*n^2) =
        (a + 3*b + 9*c + 27*d - (13 + 25*r)) +
          (b + 6*c + 27*d - (3 + 10*r)) * (n-5) +
          (c + 9*d - r) * (n-5)^2 + d * (n-5)^3 := by
            unfold extensionSize
            ring
    _ ≤ 0 := add_nonpos (add_nonpos (add_nonpos (sub_nonpos.mpr h0) q1) q2) q3

end MathLab.RainbowMatching

#print axioms MathLab.RainbowMatching.extensionSize_le_cutoff
