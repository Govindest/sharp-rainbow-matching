module

public import FourPartWeightedTree
public import FourPartAtThreeFastCoverage
public import FourPartAtThreeExact

@[expose] public section

namespace RainbowParametric.FourPartAtThree

/-- A node covers all qualifying downsets inside its upper mask. The
witness is an allowed third trace. Its columns of support can be
present in the unknown downset or absent in a checked child. -/
structure CoverNode where
  upperBound : Mask
  witness : Mask
  children : List (Cell × Option Nat)
  deriving Inhabited

def lowerCone (x : Cell) : Mask := fromBits fun y => decide (pointwise y x)

theorem mem_lowerCone (x y : Cell) : y ∈ toSet (lowerCone x) ↔ pointwise y x := by
  simp [mem_toSet, lowerCone, select_fromBits]

def lowerData : Array Mask := #[1, 3, 7, 9, 27, 63, 73, 219, 511, 513, 1539, 3591, 4617, 13851, 32319, 37449, 112347, 262143, 262657, 787971, 1838599, 2363913, 7091739, 16547391, 19173961, 57521883, 134217727, 134217729, 402653187, 939524103, 1207959561, 3623878683, 8455716927, 9797894217, 29393682651, 68585259519, 68853694977, 206561084931, 481975864839, 619683254793, 1859049764379, 4337782783551, 5026319733321, 15078959199963, 35184238133247, 35253226045953, 105759678137859, 246772582321671, 317279034413577, 951837103240731, 2220953240895039, 2573485501354569, 7720456504063707, 18014398509481983, 18014398643699713, 54043195931099139, 126100790505897991, 162129587793297417, 486388763379892251, 1134907114553081919, 1315051100990079049, 3945153302970237147, 9205357706930553343, 9241386504217952769, 27724159512653858307, 64689705529525669383, 83172478537961574921, 249517435613884724763, 582207349765731024447, 674621214807910552137, 2023863644423731656411, 4722348503655373864959, 4731607904558235517441, 14194823713674706552323, 33121255331907648622087, 42584471141024119656969, 127753413423072358970907, 298091297987168837598783, 345407377032751192773193, 1036222131098253578319579, 2417851639229258349412351]

def lowerFast (x : Cell) : Mask := lowerData[x.val]!

theorem lowerFast_eq (x : Cell) : lowerFast x = lowerCone x := by
  have h : (List.finRange 81).all (fun i => lowerFast i == lowerCone i) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h x (List.mem_finRange x))

def supportMask : List (Cell × Option Nat) → Mask
  | [] => 0
  | step :: steps => lowerFast step.1 ||| supportMask steps

theorem mem_supportMask (steps : List (Cell × Option Nat)) (y : Cell) :
    y ∈ toSet (supportMask steps) ↔ ∃ step ∈ steps, pointwise y step.1 := by
  induction steps with
  | nil => rw [supportMask, zero_empty]; simp
  | cons step steps ih => simp [supportMask, lowerFast_eq, toSet_or, mem_lowerCone, ih]

def maskSubset (a b : Mask) : Bool := a &&& ~~~b == 0

theorem maskSubset_sound {a b : Mask} (h : maskSubset a b = true) :
    toSet a ⊆ toSet b := by
  have he := congrArg toSet (beq_iff_eq.mp h)
  rw [toSet_andNot, zero_empty] at he
  exact Finset.sdiff_eq_empty_iff_subset.mp he

def childAccepts (score : Mask → Nat) (needed : Nat) (nodes : Array CoverNode)
    (rank : Nat) (upperBound : Mask) (choice : Cell × Option Nat) : Bool :=
  let childMask := upperBound &&& ~~~upperFast choice.1
  match choice.2 with
  | none => decide (score childMask < needed)
  | some child => decide (child < rank ∧ child < nodes.size) &&
      (nodes[child]!).upperBound == childMask

def nodeAccepts (score : Mask → Nat) (needed : Nat) (nodes : Array CoverNode)
    (rank : Nat) : Bool :=
  let node := nodes[rank]!
  maskSubset node.witness (supportMask node.children) &&
    node.children.all (childAccepts score needed nodes rank node.upperBound)

/-- Soundness of an independently generated acyclic weighted catalog
coverage proof. It is enough that each row passes and that the supplied
score function agrees with exact mathematical weight. -/
theorem coverage_sound
    (w : Cell → Nat) (score : Mask → Nat) (needed : Nat) (nodes : Array CoverNode)
    (hscore : ∀ m, score m = maskWeight w m)
    (ha : ∀ i < nodes.size, nodeAccepts score needed nodes i = true)
    (C : Finset Cell) (hC : Down C) (hweight : needed ≤ ∑ x ∈ C, w x)
    (i : Nat) (hi : i < nodes.size) (hsub : C ⊆ toSet (nodes[i]!).upperBound) :
    ∃ j < nodes.size, toSet (nodes[j]!).witness ⊆ C := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let cur := nodes[i]!
    have accepted : maskSubset cur.witness (supportMask cur.children) = true ∧
        cur.children.all (childAccepts score needed nodes i cur.upperBound) = true :=
      (Bool.and_eq_true _ _).mp (ha i hi)
    by_cases hall : ∀ step ∈ cur.children, step.1 ∈ C
    · refine ⟨i, hi, ?_⟩
      intro a hare
      obtain ⟨step, hstep, hle⟩ := (mem_supportMask cur.children a).mp
        (maskSubset_sound accepted.1 hare)
      exact hC (hall step hstep) hle
    · push_neg at hall
      obtain ⟨step, hstep, habs⟩ := hall
      have subchild : C ⊆ toSet (cur.upperBound &&& ~~~upperFast step.1) := by
        intro x hx
        rw [upperFast_eq, toSet_andNot, Finset.mem_sdiff]
        exact ⟨hsub hx, fun hu => habs (hC hx ((mem_upper step.1 x).mp hu))⟩
      have eval := List.all_eq_true.mp accepted.2 step hstep
      unfold childAccepts at eval
      cases hs : step.2 with
      | none =>
        rw [hs] at eval
        have hh : score (cur.upperBound &&& ~~~upperFast step.1) < needed :=
          of_decide_eq_true eval
        rw [hscore] at hh
        exact (hh.not_ge (hweight.trans (weight_le_of_subset w subchild))).elim
      | some v =>
        rw [hs] at eval
        obtain ⟨hc, e⟩ := (Bool.and_eq_true _ _).mp eval
        have hc' : v < i ∧ v < nodes.size := of_decide_eq_true hc
        have e' : (nodes[v]!).upperBound = cur.upperBound &&& ~~~upperFast step.1 :=
          beq_iff_eq.mp e
        exact ih v hc'.1 hc'.2 (e' ▸ subchild)

end RainbowParametric.FourPartAtThree

#print axioms RainbowParametric.FourPartAtThree.coverage_sound
