module

public import ExpandedThresholds

@[expose] public section

namespace RainbowParametric

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def threeFour_lower_3_words : Fin 3 → ℕ := ![0xff80001ff, 0x7fc01ffff803ffff, 0xffffffffffffffffff]

theorem threeFour_lower_3 :
    ∃ F : Families 3 4 3, ¬ Rainbow F ∧
      ∀ i, offsetThreeFour 3 + i.val * 3^3 ≤ (F i).card := by
  apply obstruction_of_mask (last := 2) (parts := 4) (by decide) threeFour_lower_3_words
  · unfold Downset
    decide +kernel
  · decide +kernel
  · decide +kernel

def threeFour_lower_4_words : Fin 3 → ℕ := ![0x2781c0fff, 0x1c0e07fffffffff, 0x100ffffffffffffffff]

theorem threeFour_lower_4 :
    ∃ F : Families 3 4 4, ¬ Rainbow F ∧
      ∀ i, offsetThreeFour 4 + i.val * 4^3 ≤ (F i).card := by
  apply obstruction_of_mask (last := 2) (parts := 4) (by decide) threeFour_lower_4_words
  · unfold Downset
    decide +kernel
  · decide +kernel
  · decide +kernel

def threeFour_lower_5_words : Fin 3 → ℕ := ![0xff80c0fff, 0x1c0e07fffffffff, 0x7fffffffffffffff]

theorem threeFour_lower_5 :
    ∃ F : Families 3 4 5, ¬ Rainbow F ∧
      ∀ i, offsetThreeFour 5 + i.val * 5^3 ≤ (F i).card := by
  apply obstruction_of_mask (last := 2) (parts := 4) (by decide) threeFour_lower_5_words
  · unfold Downset
    decide +kernel
  · decide +kernel
  · decide +kernel

def fourThree_lower_4_words : Fin 4 → ℕ := ![0x3300330033, 0x33333333333333, 0x333333ff33ff33ff, 0x33ffffffffffffff]

theorem fourThree_lower_4 :
    ∃ F : Families 4 3 4, ¬ Rainbow F ∧
      ∀ i, offsetFourThree 4 + i.val * 4^2 ≤ (F i).card := by
  apply obstruction_of_mask (last := 3) (parts := 3) (by decide) fourThree_lower_4_words
  · unfold Downset
    decide +kernel
  · decide +kernel
  · decide +kernel

def fourThree_lower_5_words : Fin 4 → ℕ := ![0xfff, 0xfffffff, 0x7f077f77ff77ff, 0x7ff0fffffffffff]

theorem fourThree_lower_5 :
    ∃ F : Families 4 3 5, ¬ Rainbow F ∧
      ∀ i, offsetFourThree 5 + i.val * 5^2 ≤ (F i).card := by
  apply obstruction_of_mask (last := 3) (parts := 3) (by decide) fourThree_lower_5_words
  · unfold Downset
    decide +kernel
  · decide +kernel
  · decide +kernel

def fourThree_lower_6_words : Fin 4 → ℕ := ![0x13001300131133, 0x11331133113333ff, 0x333f333f333f333f, 0x33ff33ff33ffffff]

theorem fourThree_lower_6 :
    ∃ F : Families 4 3 6, ¬ Rainbow F ∧
      ∀ i, offsetFourThree 6 + i.val * 6^2 ≤ (F i).card := by
  apply obstruction_of_mask (last := 3) (parts := 3) (by decide) fourThree_lower_6_words
  · unfold Downset
    decide +kernel
  · decide +kernel
  · decide +kernel

def fourThree_lower_7_words : Fin 4 → ℕ := ![0x113011301130113, 0x33f033f033f033f, 0xff0fff1fff1fff, 0x1fff1fff1fff1fff]

theorem fourThree_lower_7 :
    ∃ F : Families 4 3 7, ¬ Rainbow F ∧
      ∀ i, offsetFourThree 7 + i.val * 7^2 ≤ (F i).card := by
  apply obstruction_of_mask (last := 3) (parts := 3) (by decide) fourThree_lower_7_words
  · unfold Downset
    decide +kernel
  · decide +kernel
  · decide +kernel

def fourThree_lower_8_words : Fin 4 → ℕ := ![0x33003300330033, 0xf000f11ff33ff, 0xff33ff33ff33ff, 0x33ff33ff33ff33ff]

theorem fourThree_lower_8 :
    ∃ F : Families 4 3 8, ¬ Rainbow F ∧
      ∀ i, offsetFourThree 8 + i.val * 8^2 ≤ (F i).card := by
  apply obstruction_of_mask (last := 3) (parts := 3) (by decide) fourThree_lower_8_words
  · unfold Downset
    decide +kernel
  · decide +kernel
  · decide +kernel

def fourThree_lower_9_words : Fin 4 → ℕ := ![0x33003300331133, 0x11331133113333ff, 0xff33ff33ff33ff, 0x33ff33ff33ff33ff]

theorem fourThree_lower_9 :
    ∃ F : Families 4 3 9, ¬ Rainbow F ∧
      ∀ i, offsetFourThree 9 + i.val * 9^2 ≤ (F i).card := by
  apply obstruction_of_mask (last := 3) (parts := 3) (by decide) fourThree_lower_9_words
  · unfold Downset
    decide +kernel
  · decide +kernel
  · decide +kernel

end RainbowParametric
#print axioms RainbowParametric.threeFour_lower_3
#print axioms RainbowParametric.threeFour_lower_4
#print axioms RainbowParametric.threeFour_lower_5
#print axioms RainbowParametric.fourThree_lower_4
#print axioms RainbowParametric.fourThree_lower_5
#print axioms RainbowParametric.fourThree_lower_6
#print axioms RainbowParametric.fourThree_lower_7
#print axioms RainbowParametric.fourThree_lower_8
#print axioms RainbowParametric.fourThree_lower_9
