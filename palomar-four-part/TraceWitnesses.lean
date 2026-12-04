module

public import ParametricTrace
public import Mathlib

@[expose] public section

namespace RainbowParametric

/-- Encode a tuple by its base-`s` digits, with its first coordinate least significant. -/
def cellIndex (s k : ℕ) (x : Edge k s) : ℕ :=
  (List.ofFn fun i : Fin k => (x i).val * s^i.val).sum

/-- A trace supplied as a bit mask. -/
def maskTrace (s k : ℕ) (word : ℕ) : Finset (Edge k s) :=
  Finset.univ.filter fun x => word.testBit (cellIndex s k x)

def traceSystem {s k : ℕ} (words : Fin s → ℕ) : Families s k s :=
  fun i => maskTrace s k (words i)

/-- Enumerate all functions whose values belong to a specified list. -/
def functionChoices {α : Type} (options : List α) : (k : ℕ) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 => options.flatMap fun a => (functionChoices options k).map (Fin.cons a)

theorem mem_functionChoices {α : Type} {k : ℕ} (options : List α)
    (f : Fin k → α) (h : ∀ i, f i ∈ options) : f ∈ functionChoices options k := by
  induction k with
  | zero =>
    simpa [functionChoices] using (Subsingleton.elim f Fin.elim0)
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0, h 0, List.mem_map.mpr ⟨Fin.tail f, ih _ (fun i => h i.succ), ?_⟩⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]

def columnChoices (last : ℕ) : List (Fin (last + 1) → Fin (last + 1)) :=
  (functionChoices (List.finRange (last + 1)) (last + 1)).filter fun col =>
    decide (List.ofFn col).Nodup

theorem mem_columnChoices {last : ℕ} (f : Fin (last + 1) → Fin (last + 1))
    (hf : Function.Injective f) : f ∈ columnChoices last :=
  List.mem_filter.mpr ⟨mem_functionChoices _ f (fun i => List.mem_finRange (f i)),
    decide_eq_true (List.nodup_ofFn_ofInjective hf)⟩

/-- Exact checking of candidate choices, enumerating permutations per part. -/
def maskRainbow (last k : ℕ) (words : Fin (last + 1) → ℕ) : Bool :=
  (functionChoices (columnChoices last) k).any fun columns =>
    (List.finRange (last + 1)).all fun i =>
      (words i).testBit (cellIndex (last + 1) k (fun j => columns j i))

theorem no_rainbow_of_mask_check {last k : ℕ} {words : Fin (last + 1) → ℕ}
    (h : maskRainbow last k words = false) : ¬ Rainbow (traceSystem (k := k) words) := by
  rintro ⟨e, he, hinj⟩
  have tested : maskRainbow last k words = true := by
    apply List.any_eq_true.mpr
    refine ⟨fun j i => e i j, mem_functionChoices _ _ (fun j => mem_columnChoices _ (hinj j)), ?_⟩
    exact List.all_eq_true.mpr (fun i _ => (Finset.mem_filter.mp (he i)).2)
  rw [h] at tested
  contradiction

def weightedTrace {parts last : ℕ} (n : ℕ) (D : Finset (Edge parts (last + 1))) : ℕ :=
  ∑ y ∈ D, (n - last) ^ (Finset.univ.filter (fun j : Fin parts => (y j).val = last)).card

theorem obstruction_of_mask {last parts n cutoff : ℕ} (hn : last + 1 ≤ n)
    (words : Fin (last + 1) → ℕ)
    (hdown : ∀ i, Downset (traceSystem (k := parts) words i))
    (hcheck : maskRainbow last parts words = false)
    (hsize : ∀ i, cutoff + i.val * n^(parts - 1) ≤ weightedTrace n (traceSystem (k := parts) words i)) :
    ∃ F : Families (last + 1) parts n, ¬ Rainbow F ∧
      ∀ i, cutoff + i.val * n^(parts - 1) ≤ (F i).card := by
  refine ⟨fun i => clampExtension (traceSystem (k := parts) words i), ?_, ?_⟩
  · exact fun h => no_rainbow_of_mask_check hcheck ((rainbow_clampExtension_iff hn _ hdown).mp h)
  · intro i
    rw [card_clampExtension hn]
    exact hsize i

end RainbowParametric
