module

public import FlagshipFinite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace FlagshipFinite
open scoped BigOperators

set_option maxHeartbeats 1500000

def natWeight (m : Mask) (ws : List Entry) : ℕ :=
  ws.foldr (fun (i,w) acc => (if selected m i then w else 0) + acc) 0

theorem natWeight_le (m : Mask) (ws : List Entry) :
    natWeight m ws ≤ (ws.map Prod.snd).sum := by
  induction ws with
  | nil => simp [natWeight]
  | cons p ps ih =>
    obtain ⟨i,w⟩ := p
    by_cases h : selected m i <;> simp_all [natWeight] <;> omega

theorem weight_toNat (m : Mask) (ws : List Entry) (h : (ws.map Prod.snd).sum < 256) :
    (weight m ws).toNat = natWeight m ws := by
  induction ws with
  | nil => simp [weight, natWeight]
  | cons p ps ih =>
    obtain ⟨i,w⟩ := p
    have hsum : w + (ps.map Prod.snd).sum < 256 := h
    have htail : (ps.map Prod.snd).sum < 256 := by omega
    have hw : w < 256 := by omega
    have hnr := natWeight_le m ps
    change ((if selected m i then BitVec.ofNat 8 w else 0) + weight m ps).toNat =
      (if selected m i then w else 0) + natWeight m ps
    rw [BitVec.toNat_add, ih htail]
    by_cases hi : selected m i
    · simp only [hi, if_true, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega)]
    · simp [hi, Nat.mod_eq_of_lt (show natWeight m ps < 256 by omega)]

theorem cap_natWeight (m : Mask) {ts : List (List Entry × Weight)}
    (h : above m ts = false) {ws : List Entry} {c : Weight} (hw : (ws,c) ∈ ts)
    (small : (ws.map Prod.snd).sum < 256) : natWeight m ws ≤ c.toNat := by
  by_contra ht
  have hlt : c < weight m ws := by
    rw [BitVec.lt_def, weight_toNat m ws small]
    omega
  have ht' : above m ts = true := List.any_eq_true.mpr ⟨(ws,c),hw,decide_eq_true hlt⟩
  simp_all

def twos (i : Fin 27) : ℕ :=
  (if i.val / 9 = 2 then 1 else 0) +
    (if i.val / 3 % 3 = 2 then 1 else 0) + (if i.val % 3 = 2 then 1 else 0)

def maskValue (m : Mask) (n : ℕ) : ℕ :=
  ∑ i : Fin 27, if selected m i.val then (n-2)^twos i else 0

theorem natWeight_ofFn (m : Mask) {n : ℕ} (f : Fin n → Entry) :
    natWeight m (List.ofFn f) = ∑ i : Fin n, if selected m (f i).1 then (f i).2 else 0 := by
  induction n with
  | zero => simp [natWeight]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change (if selected m (f 0).1 then (f 0).2 else 0) +
        natWeight m (List.ofFn (fun j => f j.succ)) = _
    rw [ih]

theorem maskValue3 (m : Mask) : maskValue m 3 = natWeight m weights0_0 := by
  calc
    _ = natWeight m (List.ofFn (fun i : Fin 27 => (i.val, (3-2)^twos i))) := (natWeight_ofFn m (fun i : Fin 27 => (i.val, (3-2)^twos i))).symm
    _ = _ := congrArg (natWeight m) (by decide)

theorem maskValue4 (m : Mask) : maskValue m 4 = natWeight m weights1_0 := by
  calc
    _ = natWeight m (List.ofFn (fun i : Fin 27 => (i.val, (4-2)^twos i))) := (natWeight_ofFn m (fun i : Fin 27 => (i.val, (4-2)^twos i))).symm
    _ = _ := congrArg (natWeight m) (by decide)

theorem maskValue5 (m : Mask) : maskValue m 5 = natWeight m weights2_0 := by
  calc
    _ = natWeight m (List.ofFn (fun i : Fin 27 => (i.val, (5-2)^twos i))) := (natWeight_ofFn m (fun i : Fin 27 => (i.val, (5-2)^twos i))).symm
    _ = _ := congrArg (natWeight m) (by decide)

def coeff (j : ℕ) (i : Fin 27) : ℕ := Nat.choose (twos i) j * 3^(twos i-j)

def csum (m : Mask) (j : ℕ) : ℕ :=
  ∑ i : Fin 27, if selected m i.val then coeff j i else 0

theorem csum0 (m : Mask) : csum m 0 = natWeight m weights3_0 := by
  calc
    _ = natWeight m (List.ofFn (fun i : Fin 27 => (i.val, coeff 0 i))) := (natWeight_ofFn m (fun i : Fin 27 => (i.val, coeff 0 i))).symm
    _ = _ := congrArg (natWeight m) (by decide)

theorem csum1 (m : Mask) : csum m 1 = natWeight m weights3_1 := by
  calc
    _ = natWeight m (List.ofFn (fun i : Fin 27 => (i.val, coeff 1 i))) := (natWeight_ofFn m (fun i : Fin 27 => (i.val, coeff 1 i))).symm
    _ = _ := congrArg (natWeight m) (by decide)

theorem csum2 (m : Mask) : csum m 2 = natWeight m weights3_2 := by
  calc
    _ = natWeight m (List.ofFn (fun i : Fin 27 => (i.val, coeff 2 i))) := (natWeight_ofFn m (fun i : Fin 27 => (i.val, coeff 2 i))).symm
    _ = _ := congrArg (natWeight m) (by decide)

theorem csum3 (m : Mask) : csum m 3 = natWeight m weights3_3 := by
  calc
    _ = natWeight m (List.ofFn (fun i : Fin 27 => (i.val, coeff 3 i))) := (natWeight_ofFn m (fun i : Fin 27 => (i.val, coeff 3 i))).symm
    _ = _ := congrArg (natWeight m) (by decide)

theorem expand_value (m : Mask) (t : ℕ) :
    maskValue m (t+5) = csum m 0 + csum m 1 * t + csum m 2 * t^2 + csum m 3 * t^3 := by
  let w (j : ℕ) (i : Fin 27) := if selected m i.val then coeff j i else 0
  change (∑ i : Fin 27, if selected m i.val then (t+5-2)^twos i else 0) =
    (∑ i, w 0 i) + (∑ i, w 1 i)*t + (∑ i, w 2 i)*t^2 + (∑ i, w 3 i)*t^3
  calc
    _ = ∑ i : Fin 27, (w 0 i + w 1 i*t + w 2 i*t^2 + w 3 i*t^3) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hs : selected m i.val
      · simp only [w, hs, if_true, show t+5-2=t+3 by omega]
        have hk : twos i < 4 := by unfold twos; split <;> split <;> split <;> decide
        interval_cases h : twos i <;> norm_num [coeff, h, Nat.choose] <;> ring
      · simp [w, hs]
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_mul]

def familyTests (t : ℕ) (r : Fin 3) : List (List Entry × Weight) :=
  match t, r.val with
  | 0, 0 => tests0_0
  | 0, 1 => tests0_1
  | 0, _ => tests0_2
  | 1, 0 => tests1_0
  | 1, 1 => tests1_1
  | 1, _ => tests1_2
  | 2, 0 => tests2_0
  | 2, 1 => tests2_1
  | 2, _ => tests2_2
  | _, 0 => tests3_0
  | _, 1 => tests3_1
  | _, _ => tests3_2

theorem scalar0 (m : Mask) (r : Fin 3)
    (h : above m (familyTests 0 r) = false) : maskValue m 3 ≤ 6 + r.val*3^2 := by
  rw [maskValue3]
  have hm : (weights0_0, BitVec.ofNat 8 (6 + r.val*3^2)) ∈ familyTests 0 r := by
    fin_cases r <;> decide
  have hc := cap_natWeight m h hm (by decide)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 6 + r.val*3^2 < 256 by omega)] using hc

theorem scalar1 (m : Mask) (r : Fin 3)
    (h : above m (familyTests 1 r) = false) : maskValue m 4 ≤ 8 + r.val*4^2 := by
  rw [maskValue4]
  have hm : (weights1_0, BitVec.ofNat 8 (8 + r.val*4^2)) ∈ familyTests 1 r := by
    fin_cases r <;> decide
  have hc := cap_natWeight m h hm (by decide)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 + r.val*4^2 < 256 by omega)] using hc

theorem scalar2 (m : Mask) (r : Fin 3)
    (h : above m (familyTests 2 r) = false) : maskValue m 5 ≤ 12 + r.val*5^2 := by
  rw [maskValue5]
  have hm : (weights2_0, BitVec.ofNat 8 (12 + r.val*5^2)) ∈ familyTests 2 r := by
    fin_cases r <;> decide
  have hc := cap_natWeight m h hm (by decide)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 12 + r.val*5^2 < 256 by omega)] using hc

theorem uniform (m : Mask) (r : Fin 3) (t : ℕ)
    (h : above m (familyTests 3 r) = false) :
    maskValue m (t+5) ≤ 3*(t+5)-2 + r.val*(t+5)^2 := by
  have hm0 : (weights3_0, BitVec.ofNat 8 (13+25*r.val)) ∈ familyTests 3 r := by
    fin_cases r <;> decide
  have hm1 : (weights3_1, BitVec.ofNat 8 (3+10*r.val)) ∈ familyTests 3 r := by
    fin_cases r <;> decide
  have hm2 : (weights3_2, BitVec.ofNat 8 r.val) ∈ familyTests 3 r := by
    fin_cases r <;> decide
  have hm3 : (weights3_3, 0) ∈ familyTests 3 r := by
    fin_cases r <;> decide
  have h0 : csum m 0 ≤ 13+25*r.val := by
    rw [csum0]
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 13+25*r.val < 256 by omega)]
      using cap_natWeight m h hm0 (by decide)
  have h1 : csum m 1 ≤ 3+10*r.val := by
    rw [csum1]
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 3+10*r.val < 256 by omega)]
      using cap_natWeight m h hm1 (by decide)
  have h2 : csum m 2 ≤ r.val := by
    rw [csum2]
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r.val < 256 by omega)]
      using cap_natWeight m h hm2 (by decide)
  have h3 : csum m 3 ≤ 0 := by
    rw [csum3]
    simpa using cap_natWeight m h hm3 (by decide)
  rw [expand_value]
  calc
    _ ≤ (13+25*r.val)+(3+10*r.val)*t+r.val*t^2+0*t^3 := by gcongr
    _ = _ := by rw [show 3*(t+5)-2 = 3*t+13 by omega]; ring

end FlagshipFinite
