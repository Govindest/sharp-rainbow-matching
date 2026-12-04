module

public import TraceWitnesses

@[expose] public section

namespace RainbowParametric

def StrictCutoff (s k n cutoff : ℕ) : Prop :=
  ∀ F : Families s k n, (∀ i, cutoff + i.val * n^(k - 1) < (F i).card) → Rainbow F

def offsetThreeFour (n : ℕ) : ℕ :=
  if n = 3 then 18 else if n = 4 then 35 else if n = 5 then 60 else 3*n^2-n-1

def offsetFourThree (n : ℕ) : ℕ :=
  if n = 4 then 12 else if n = 5 then 15 else if n = 6 then 23 else
  if n = 7 then 28 else if n = 8 then 32 else if n = 9 then 39 else 5*n-3

/-- Finite weighted trace exclusion in any fixed number of colours and parts. -/
def TraceExclusion (last k n cutoff : ℕ) : Prop :=
  ∀ D : Families (last + 1) k (last + 1),
    (∀ i, Downset (D i)) → (∀ i, cutoff + i.val * n^(k - 1) < weightedTrace n (D i)) → Rainbow D

/-- The finite certificate need only concern the traces and weighted sizes. -/
theorem strictCutoff_of_traceExclusion {last k n cutoff : ℕ} (hn : last + 1 ≤ n)
    (h : TraceExclusion last k n cutoff) : StrictCutoff (last + 1) k n cutoff := by
  intro F hsize
  by_contra hno
  obtain ⟨D, hd, hD, hweight⟩ := ambient_trace_bridge hn F hno
  exact hD (h D hd (fun i => (hsize i).trans_le (hweight i)))

/-- A trace certificate and an obstruction attaining the cutoff prove exactness. -/
theorem exact_of_traceExclusion {last k n cutoff : ℕ} (hn : last + 1 ≤ n)
    (upper : TraceExclusion last k n cutoff)
    (lower : ∃ F : Families (last + 1) k n, ¬ Rainbow F ∧
      ∀ i, cutoff + i.val * n^(k - 1) ≤ (F i).card) :
    IsLeast {c : ℕ | StrictCutoff (last + 1) k n c} cutoff := by
  refine ⟨strictCutoff_of_traceExclusion hn upper, ?_⟩
  intro c hc
  change StrictCutoff (last + 1) k n c at hc
  show cutoff ≤ c
  by_contra! hlt
  obtain ⟨F, hno, hsize⟩ := lower
  exact hno (hc F (fun i => (Nat.add_lt_add_right hlt _).trans_le (hsize i)))

end RainbowParametric

#print axioms RainbowParametric.exact_of_traceExclusion
