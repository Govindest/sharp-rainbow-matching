module

public import TraceWitnesses

@[expose] public section

namespace RainbowParametric

def topCount {parts last : ℕ} (y : Edge parts (last + 1)) : Fin (parts + 1) :=
  ⟨(Finset.univ.filter (fun j : Fin parts => (y j).val = last)).card,
    Nat.lt_succ_of_le (by
      simpa using (Finset.card_le_univ
        (Finset.univ.filter (fun j : Fin parts => (y j).val = last))))⟩

def coefficients {parts last : ℕ} (D : Finset (Edge parts (last + 1))) (degree : Fin (parts + 1)) : ℕ :=
  (D.filter fun y => topCount y = degree).card

theorem weightedTrace_eq_polynomial {parts last : ℕ} (D : Finset (Edge parts (last + 1))) (n : ℕ) :
    weightedTrace n D = ∑ degree : Fin (parts + 1), coefficients D degree * (n-last)^degree.val := by
  change (∑ y ∈ D, (n-last)^(topCount y).val) = _
  rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.univ) (g := topCount)
    (fun _ _ => Finset.mem_univ _) (fun d : Fin (parts + 1) => (n-last)^d.val)]
  simp [Finset.sum_const, nsmul_eq_mul, coefficients]

theorem coefficients_le_univ {parts last : ℕ} (D : Finset (Edge parts (last + 1))) (degree : Fin (parts + 1)) :
    coefficients D degree ≤ coefficients (Finset.univ : Finset (Edge parts (last + 1))) degree :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ D))

end RainbowParametric

#print axioms RainbowParametric.weightedTrace_eq_polynomial
