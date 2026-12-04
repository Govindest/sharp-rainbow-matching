module

public import FourPartAtThreeCoverage
public import FourPartAtThreeData

@[expose] public section

namespace RainbowParametric.FourPartAtThree

/-- The two symbols not used by a chosen second-family cell. -/
def other (v : Fin 3) (choose : Bool) : Fin 3 :=
  Fin.ofNat 3 (v.val + (if choose then 1 else 2))

theorem other_distinct (v : Fin 3) (choose : Bool) :
    other v choose ≠ v ∧ other v choose ≠ other v (!choose) ∧ v ≠ other v (!choose) := by
  fin_cases v <;> cases choose <;> decide

def firstChoice (b : Cell) (word : Nat) : Cell :=
  code (fun j => other (tuple b j) (word.testBit j.val))

def thirdChoice (b : Cell) (word : Nat) : Cell :=
  code (fun j => other (tuple b j) (!(word.testBit j.val)))

theorem choice_separated (b : Cell) (word : Nat) :
    separated (firstChoice b word) b (thirdChoice b word) := by
  intro j
  unfold firstChoice thirdChoice
  simp only [tuple_code]
  exact other_distinct (tuple b j) (word.testBit j.val)

def appendChoices (x b : Cell) : List Nat → Mask
  | [] => 0
  | t :: rest =>
    let m := appendChoices x b rest
    if pointwise (firstChoice b t) x then single (thirdChoice b t) ||| m else m

theorem appendChoices_sound (x b c : Cell) (ts : List Nat) (hc : c ∈ toSet (appendChoices x b ts)) :
    ∃ a, pointwise a x ∧ separated a b c := by
  induction ts with
  | nil =>
    rw [appendChoices, zero_empty] at hc
    exact (Finset.notMem_empty _ hc).elim
  | cons t ts ih =>
    by_cases h : pointwise (firstChoice b t) x
    · simp only [appendChoices, if_pos h, toSet_or, toSet_single, Finset.mem_union, Finset.mem_singleton] at hc
      rcases hc with hEq | hmem
      · subst c; exact ⟨_, h, choice_separated b t⟩
      · exact ih hmem
    · exact ih (by simpa [appendChoices, h] using hc)

def computed (x b : Cell) : Mask := appendChoices x b (List.range 16)

def rowCorrect (x : Cell) : Bool :=
  (List.finRange 81).all fun b => stored x b == 0 || stored x b == computed x b

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem row0 : rowCorrect 0 = true := by decide +kernel
private theorem row1 : rowCorrect 1 = true := by decide +kernel
private theorem row2 : rowCorrect 2 = true := by decide +kernel
private theorem row3 : rowCorrect 3 = true := by decide +kernel
private theorem row4 : rowCorrect 4 = true := by decide +kernel
private theorem row5 : rowCorrect 5 = true := by decide +kernel
private theorem row6 : rowCorrect 6 = true := by decide +kernel
private theorem row7 : rowCorrect 7 = true := by decide +kernel
private theorem row8 : rowCorrect 8 = true := by decide +kernel
private theorem row9 : rowCorrect 9 = true := by decide +kernel
private theorem row10 : rowCorrect 10 = true := by decide +kernel
private theorem row11 : rowCorrect 11 = true := by decide +kernel
private theorem row12 : rowCorrect 12 = true := by decide +kernel
private theorem row13 : rowCorrect 13 = true := by decide +kernel
private theorem row14 : rowCorrect 14 = true := by decide +kernel
private theorem row15 : rowCorrect 15 = true := by decide +kernel
private theorem row16 : rowCorrect 16 = true := by decide +kernel
private theorem row17 : rowCorrect 17 = true := by decide +kernel
private theorem row18 : rowCorrect 18 = true := by decide +kernel
private theorem row19 : rowCorrect 19 = true := by decide +kernel
private theorem row20 : rowCorrect 20 = true := by decide +kernel
private theorem row21 : rowCorrect 21 = true := by decide +kernel
private theorem row22 : rowCorrect 22 = true := by decide +kernel
private theorem row23 : rowCorrect 23 = true := by decide +kernel
private theorem row24 : rowCorrect 24 = true := by decide +kernel
private theorem row25 : rowCorrect 25 = true := by decide +kernel
private theorem row26 : rowCorrect 26 = true := by decide +kernel
private theorem row27 : rowCorrect 27 = true := by decide +kernel
private theorem row28 : rowCorrect 28 = true := by decide +kernel
private theorem row29 : rowCorrect 29 = true := by decide +kernel
private theorem row30 : rowCorrect 30 = true := by decide +kernel
private theorem row31 : rowCorrect 31 = true := by decide +kernel
private theorem row32 : rowCorrect 32 = true := by decide +kernel
private theorem row33 : rowCorrect 33 = true := by decide +kernel
private theorem row34 : rowCorrect 34 = true := by decide +kernel
private theorem row35 : rowCorrect 35 = true := by decide +kernel
private theorem row36 : rowCorrect 36 = true := by decide +kernel
private theorem row37 : rowCorrect 37 = true := by decide +kernel
private theorem row38 : rowCorrect 38 = true := by decide +kernel
private theorem row39 : rowCorrect 39 = true := by decide +kernel
private theorem row40 : rowCorrect 40 = true := by decide +kernel
private theorem row41 : rowCorrect 41 = true := by decide +kernel
private theorem row42 : rowCorrect 42 = true := by decide +kernel
private theorem row43 : rowCorrect 43 = true := by decide +kernel
private theorem row44 : rowCorrect 44 = true := by decide +kernel
private theorem row45 : rowCorrect 45 = true := by decide +kernel
private theorem row46 : rowCorrect 46 = true := by decide +kernel
private theorem row47 : rowCorrect 47 = true := by decide +kernel
private theorem row48 : rowCorrect 48 = true := by decide +kernel
private theorem row49 : rowCorrect 49 = true := by decide +kernel
private theorem row50 : rowCorrect 50 = true := by decide +kernel
private theorem row51 : rowCorrect 51 = true := by decide +kernel
private theorem row52 : rowCorrect 52 = true := by decide +kernel
private theorem row53 : rowCorrect 53 = true := by decide +kernel
private theorem row54 : rowCorrect 54 = true := by decide +kernel
private theorem row55 : rowCorrect 55 = true := by decide +kernel
private theorem row56 : rowCorrect 56 = true := by decide +kernel
private theorem row57 : rowCorrect 57 = true := by decide +kernel
private theorem row58 : rowCorrect 58 = true := by decide +kernel
private theorem row59 : rowCorrect 59 = true := by decide +kernel
private theorem row60 : rowCorrect 60 = true := by decide +kernel
private theorem row61 : rowCorrect 61 = true := by decide +kernel
private theorem row62 : rowCorrect 62 = true := by decide +kernel
private theorem row63 : rowCorrect 63 = true := by decide +kernel
private theorem row64 : rowCorrect 64 = true := by decide +kernel
private theorem row65 : rowCorrect 65 = true := by decide +kernel
private theorem row66 : rowCorrect 66 = true := by decide +kernel
private theorem row67 : rowCorrect 67 = true := by decide +kernel
private theorem row68 : rowCorrect 68 = true := by decide +kernel
private theorem row69 : rowCorrect 69 = true := by decide +kernel
private theorem row70 : rowCorrect 70 = true := by decide +kernel
private theorem row71 : rowCorrect 71 = true := by decide +kernel
private theorem row72 : rowCorrect 72 = true := by decide +kernel
private theorem row73 : rowCorrect 73 = true := by decide +kernel
private theorem row74 : rowCorrect 74 = true := by decide +kernel
private theorem row75 : rowCorrect 75 = true := by decide +kernel
private theorem row76 : rowCorrect 76 = true := by decide +kernel
private theorem row77 : rowCorrect 77 = true := by decide +kernel
private theorem row78 : rowCorrect 78 = true := by decide +kernel
private theorem row79 : rowCorrect 79 = true := by decide +kernel
private theorem row80 : rowCorrect 80 = true := by decide +kernel

theorem stored_sound (x b c : Cell) (hc : c ∈ toSet (stored x b)) :
    ∃ a, pointwise a x ∧ separated a b c := by
  have h : rowCorrect x = true := by
    fin_cases x
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
    · exact row29
    · exact row30
    · exact row31
    · exact row32
    · exact row33
    · exact row34
    · exact row35
    · exact row36
    · exact row37
    · exact row38
    · exact row39
    · exact row40
    · exact row41
    · exact row42
    · exact row43
    · exact row44
    · exact row45
    · exact row46
    · exact row47
    · exact row48
    · exact row49
    · exact row50
    · exact row51
    · exact row52
    · exact row53
    · exact row54
    · exact row55
    · exact row56
    · exact row57
    · exact row58
    · exact row59
    · exact row60
    · exact row61
    · exact row62
    · exact row63
    · exact row64
    · exact row65
    · exact row66
    · exact row67
    · exact row68
    · exact row69
    · exact row70
    · exact row71
    · exact row72
    · exact row73
    · exact row74
    · exact row75
    · exact row76
    · exact row77
    · exact row78
    · exact row79
    · exact row80

  have hr := List.all_eq_true.mp h b (List.mem_finRange b)
  rcases Bool.or_eq_true_iff.mp hr with hz | he
  · rw [beq_iff_eq.mp hz, zero_empty] at hc
    exact (Finset.notMem_empty _ hc).elim
  · rw [beq_iff_eq.mp he] at hc
    exact appendChoices_sound _ _ _ _ hc

end RainbowParametric.FourPartAtThree
