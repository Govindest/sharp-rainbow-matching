module

public import Mathlib

@[expose] public section

namespace RainbowParametric

/-- Horner evaluation, with coefficients listed in descending order. -/
def horner (x : ℤ) : ℤ → List ℤ → ℤ
  | acc, [] => acc
  | acc, a :: rest => horner x (acc * x + a) rest

private theorem horner_pos {x cap acc : ℤ} (hx : cap + 1 ≤ x) (hc : 0 ≤ cap)
    (ha : 0 < acc) (as : List ℤ) (hb : ∀ a ∈ as, -cap ≤ a) :
    0 < horner x acc as := by
  induction as generalizing acc with
  | nil => exact ha
  | cons a as ih =>
    have hac : 1 ≤ acc := by omega
    have xx : 0 ≤ x := by omega
    have hmul : x ≤ acc * x := by
      simpa using (mul_le_mul_of_nonneg_right hac xx)
    apply ih (by have := hb a (by simp); omega)
    intro b h
    exact hb b (by simp [h])

private theorem horner_neg {x cap acc : ℤ} (hx : cap + 1 ≤ x) (hc : 0 ≤ cap)
    (ha : acc < 0) (as : List ℤ) (hb : ∀ a ∈ as, a ≤ cap) :
    horner x acc as < 0 := by
  induction as generalizing acc with
  | nil => exact ha
  | cons a as ih =>
    have hac : acc ≤ -1 := by omega
    have xx : 0 ≤ x := by omega
    have hmul : acc * x ≤ -x := by
      simpa using (mul_le_mul_of_nonneg_right hac xx)
    apply ih (by have := hb a (by simp); omega)
    intro b h
    exact hb b (by simp [h])

/-- Once the argument exceeds every absolute coefficient, the sign of
a polynomial is determined by its first nonzero coefficient. -/
theorem horner_sign_stable {x y cap : ℤ} (hx : cap + 1 ≤ x) (hy : cap + 1 ≤ y)
    (hc : 0 ≤ cap) (as : List ℤ) (hb : ∀ a ∈ as, -cap ≤ a ∧ a ≤ cap) :
    0 ≤ horner x 0 as ↔ 0 ≤ horner y 0 as := by
  induction as with
  | nil => simp [horner]
  | cons a as ih =>
    have ht : ∀ b ∈ as, -cap ≤ b ∧ b ≤ cap := fun b h => hb b (by simp [h])
    simp only [horner, zero_mul, zero_add]
    rcases lt_trichotomy a 0 with hn | he | hp
    · have hn1 := horner_neg hx hc hn as (fun b h => (ht b h).2)
      have hn2 := horner_neg hy hc hn as (fun b h => (ht b h).2)
      exact iff_of_false (not_le.mpr hn1) (not_le.mpr hn2)
    · simpa only [he] using ih ht
    · have hp1 := horner_pos hx hc hp as (fun b h => (ht b h).1)
      have hp2 := horner_pos hy hc hp as (fun b h => (ht b h).1)
      exact iff_of_true hp1.le hp2.le

/-- All trace-size comparisons for the three-family, four-part candidate
stabilize once the part size is at least 38. The five bounds are the
numbers of trace cells with respectively 0, 1, 2, 3, and 4 top entries. -/
theorem three_four_cutoff_stable (i a b c d e x : ℤ)
    (hi0 : 0 ≤ i) (hi2 : i ≤ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ 16) (hb0 : 0 ≤ b) (hb : b ≤ 32)
    (hc0 : 0 ≤ c) (hc : c ≤ 24) (hd0 : 0 ≤ d) (hd : d ≤ 8)
    (he0 : 0 ≤ e) (he : e ≤ 1) (hx : 36 ≤ x) :
    i * (x + 2)^3 + 3 * (x + 2)^2 - (x + 2) ≤ a + b*x + c*x^2 + d*x^3 + e*x^4 ↔
    i * 38^3 + 3 * 38^2 - 38 ≤ a + b*36 + c*36^2 + d*36^3 + e*36^4 := by
  let as := [e, d-i, c-(6*i+3), b-(12*i+11), a-(8*i+10)]
  have h := horner_sign_stable (x := x) (y := 36) (cap := 35) hx (by decide) (by decide) as
    (by
      intro u hu
      simp only [as, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with h | h | h | h | h <;> subst u <;> omega)
  have left (t : ℤ) : horner t 0 as =
      a + b*t + c*t^2 + d*t^3 + e*t^4 - (i * (t + 2)^3 + 3 * (t + 2)^2 - (t + 2)) := by
    simp only [as, horner]
    ring
  rw [left, left, sub_nonneg, sub_nonneg] at h
  exact h

/-- A finite envelope also handles the four-family certificate without
requiring the full eventual sign stabilization threshold. -/
theorem four_three_cutoff_envelope (i a b c d t : ℤ)
    (hi0 : 0 ≤ i) (hb : b ≤ 27) (ht : 7 ≤ t)
    (hA : d = 0)
    (hB : c - i < 0 ∨
      c - i = 0 ∧ (b - (6*i+5) < 0 ∨
        b - (6*i+5) = 0 ∧ a - (9*i+13) < 0))
    (h : i*t^2+(6*i+5)*t+(9*i+13) ≤ a+b*t+c*t^2+d*t^3)
    (hi1 : c - i < 0 → 1 ≤ i) :
    i*7^2+(6*i+5)*7+(9*i+13) ≤ a+b*7+c*7^2+d*7^3 ∨
    i*8^2+(6*i+5)*8+(9*i+13) ≤ a+b*8+c*8^2+d*8^3 := by
  subst d
  by_cases ht' : t = 7
  · left
    simpa [ht'] using h
  · right
    have ht8 : 8 ≤ t := by omega
    have hq : 0 ≤ (t - 8) * (t + 8) := by positivity
    rcases hB with hq' | ⟨heq, hlinear⟩
    · have hcoeff : c - i ≤ -1 := by omega
      have hi := hi1 hq'
      have hl : b - (6*i+5) ≤ 16 := by omega
      have hh := mul_le_mul_of_nonneg_right hcoeff hq
      have hm := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr ht8)
      have ht_sq : 0 ≤ (t - 8)^2 := sq_nonneg _
      nlinarith
    · have hz : 0 ≤ t - 8 := sub_nonneg.mpr ht8
      have hl : b - (6*i+5) ≤ 0 := by
        rcases hlinear with hn | ⟨he, _⟩ <;> omega
      have hm := mul_nonpos_of_nonpos_of_nonneg hl hz
      nlinarith

end RainbowParametric

#print axioms RainbowParametric.three_four_cutoff_stable

#print axioms RainbowParametric.four_three_cutoff_envelope
