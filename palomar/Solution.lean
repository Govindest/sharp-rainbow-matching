module

public import RainbowExactThreshold

public section

namespace SharpRainbowMatching

/-- Exact least strict offset in the three-family, three-part specialization
of Kupavskii–Popova Problem 24 and Saengrungkongka Open Question 1.3. -/
theorem exact_three_family_three_part :
    ∀ n : ℕ, 3 ≤ n →
      IsLeast
        {c : ℕ | ∀ F : Fin 3 → Finset (Fin 3 → Fin n),
          (∀ i, c + i.val * n^2 < (F i).card) →
          ∃ e : Fin 3 → Fin 3 → Fin n, (∀ i, e i ∈ F i) ∧
            ∀ j, Function.Injective (fun i => e i j)}
        (if n = 3 then 6 else if n = 4 then 8 else if n = 5 then 12 else 3*n-2) := by
  exact RainbowMatching.exact_three_family_three_part

end SharpRainbowMatching

#print axioms SharpRainbowMatching.exact_three_family_three_part
