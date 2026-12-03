module

public import Std
public import Init.Data.BitVec.Lemmas

@[expose] public section

namespace FlagshipFinite

abbrev Mask := BitVec 27
abbrev Weight := BitVec 8
abbrev Entry := Nat × Nat

def selected (m : Mask) (i : Nat) : Bool := m.getLsbD i

def respects (m : Mask) (ps : List (Nat × Nat)) : Bool :=
  ps.all fun (i,j) => !selected m i || selected m j

def subset (f : Mask) (m : Mask) : Bool := decide ((m &&& f) = f)

def containsOne (m : Mask) (fs : List Mask) : Bool :=
  fs.any fun f => subset f m

def weight (m : Mask) (ws : List Entry) : Weight :=
  ws.foldr (fun (i,w) acc => (if selected m i then BitVec.ofNat 8 w else 0) + acc) 0

def above (m : Mask) (tests : List (List Entry × Weight)) : Bool :=
  tests.any fun (ws, c) => c < weight m ws

abbrev Triple := Nat × Nat × Nat

def separate (i j : Nat) : Bool :=
  (i / 9 != j / 9) && (i / 3 % 3 != j / 3 % 3) && (i % 3 != j % 3)

def legal (p : Triple) : Bool :=
  (p.1 < 27) && (p.2.1 < 27) && (p.2.2 < 27) &&
  separate p.1 p.2.1 && separate p.1 p.2.2 && separate p.2.1 p.2.2

def hit (a b c : Mask) (p : Triple) : Bool :=
  selected a p.1 && selected b p.2.1 && selected c p.2.2

def row (a : Mask) (cs bs : List Mask) (ms : List Triple) : Bool :=
  cs.all fun c =>
    let mid := ms.filter (fun p => selected a p.1 && selected c p.2.2)
    bs.all fun b => mid.any fun p => selected b p.2.1

theorem subset_selected {f m : Mask} {i : Nat} (h : subset f m = true)
    (hi : selected f i = true) : selected m i = true := by
  have e : m &&& f = f := of_decide_eq_true h
  have he := congrArg (fun v : Mask => v.getLsbD i) e
  simpa [BitVec.getLsbD_and, selected, show f.getLsbD i = true from hi] using he

theorem witness_of_row {a c b A B C : Mask} {bs cs : List Mask}
    {ms : List Triple} (hw : ms.all legal = true) (hr : row a cs bs ms = true)
    (hb : b ∈ bs) (hc : c ∈ cs) (hA : subset a A = true)
    (hB : subset b B = true) (hC : subset c C = true) :
    ∃ p, legal p = true ∧ hit A B C p = true := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hr c hc) b hb
  obtain ⟨p, hp, hb'⟩ := List.any_eq_true.mp hh
  obtain ⟨hpm, hac⟩ := List.mem_filter.mp hp
  obtain ⟨ha', hc'⟩ := Bool.and_eq_true_iff.mp hac
  exact ⟨p, List.all_eq_true.mp hw p hpm,
    by simp [hit, subset_selected hA ha', subset_selected hB hb', subset_selected hC hc']⟩

def predecessors : List (Nat × Nat) := [(1, 0), (2, 1), (3, 0), (4, 1), (4, 3), (5, 2), (5, 4), (6, 3), (7, 4), (7, 6), (8, 5), (8, 7), (9, 0), (10, 1), (10, 9), (11, 2), (11, 10), (12, 3), (12, 9), (13, 4), (13, 10), (13, 12), (14, 5), (14, 11), (14, 13), (15, 6), (15, 12), (16, 7), (16, 13), (16, 15), (17, 8), (17, 14), (17, 16), (18, 9), (19, 10), (19, 18), (20, 11), (20, 19), (21, 12), (21, 18), (22, 13), (22, 19), (22, 21), (23, 14), (23, 20), (23, 22), (24, 15), (24, 21), (25, 16), (25, 22), (25, 24), (26, 17), (26, 23), (26, 25)]
def weights0_0 : List Entry := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1)]
def tests0_0 : List (List Entry × Weight) := [(weights0_0, 6)]
def tests0_1 : List (List Entry × Weight) := [(weights0_0, 15)]
def tests0_2 : List (List Entry × Weight) := [(weights0_0, 24)]
def weights1_0 : List Entry := [(0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (6, 2), (7, 2), (8, 4), (9, 1), (10, 1), (11, 2), (12, 1), (13, 1), (14, 2), (15, 2), (16, 2), (17, 4), (18, 2), (19, 2), (20, 4), (21, 2), (22, 2), (23, 4), (24, 4), (25, 4), (26, 8)]
def tests1_0 : List (List Entry × Weight) := [(weights1_0, 8)]
def tests1_1 : List (List Entry × Weight) := [(weights1_0, 24)]
def tests1_2 : List (List Entry × Weight) := [(weights1_0, 40)]
def weights2_0 : List Entry := [(0, 1), (1, 1), (2, 3), (3, 1), (4, 1), (5, 3), (6, 3), (7, 3), (8, 9), (9, 1), (10, 1), (11, 3), (12, 1), (13, 1), (14, 3), (15, 3), (16, 3), (17, 9), (18, 3), (19, 3), (20, 9), (21, 3), (22, 3), (23, 9), (24, 9), (25, 9), (26, 27)]
def tests2_0 : List (List Entry × Weight) := [(weights2_0, 12)]
def tests2_1 : List (List Entry × Weight) := [(weights2_0, 37)]
def tests2_2 : List (List Entry × Weight) := [(weights2_0, 62)]
def weights3_0 : List Entry := [(0, 1), (1, 1), (2, 3), (3, 1), (4, 1), (5, 3), (6, 3), (7, 3), (8, 9), (9, 1), (10, 1), (11, 3), (12, 1), (13, 1), (14, 3), (15, 3), (16, 3), (17, 9), (18, 3), (19, 3), (20, 9), (21, 3), (22, 3), (23, 9), (24, 9), (25, 9), (26, 27)]
def weights3_1 : List Entry := [(0, 0), (1, 0), (2, 1), (3, 0), (4, 0), (5, 1), (6, 1), (7, 1), (8, 6), (9, 0), (10, 0), (11, 1), (12, 0), (13, 0), (14, 1), (15, 1), (16, 1), (17, 6), (18, 1), (19, 1), (20, 6), (21, 1), (22, 1), (23, 6), (24, 6), (25, 6), (26, 27)]
def weights3_2 : List Entry := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 1), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 1), (18, 0), (19, 0), (20, 1), (21, 0), (22, 0), (23, 1), (24, 1), (25, 1), (26, 9)]
def weights3_3 : List Entry := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0), (18, 0), (19, 0), (20, 0), (21, 0), (22, 0), (23, 0), (24, 0), (25, 0), (26, 1)]
def tests3_0 : List (List Entry × Weight) := [(weights3_0, 13), (weights3_1, 3), (weights3_2, 0), (weights3_3, 0)]
def tests3_1 : List (List Entry × Weight) := [(weights3_0, 38), (weights3_1, 13), (weights3_2, 1), (weights3_3, 0)]
def tests3_2 : List (List Entry × Weight) := [(weights3_0, 63), (weights3_1, 23), (weights3_2, 2), (weights3_3, 0)]
def frontier0_0 : List Mask := [127, 223, 575, 607, 731, 1567, 1615, 1627, 3599, 4639, 4687, 4699, 5647, 5659, 5707, 37451, 262687, 262735, 262747, 263695, 263707, 263755, 265735, 266767, 266779, 266827, 267787, 299593, 787975, 787979, 2363915, 2363977]
def frontier0_1 : List Mask := [65535, 114687, 130815, 294911, 311295, 327423, 374783, 376575, 802815, 818943, 827391, 833535, 835327, 851583, 898815, 900831, 1843199, 1851135, 1867391, 1875711, 1883775, 1883871, 2375679, 2391807, 2400255, 2406399, 2408191, 2424447, 2471679, 2473695, 2891775, 2897919, 2899711, 2915967, 2922495, 2924287, 2930431, 2932351, 2932447, 2995935, 3940095, 3948159, 3948255, 3964479, 3972735, 3972831, 3980895, 7091967, 7093887, 7093983, 7110207, 7124607, 7124703, 7126623, 7190235, 8142399, 8142431, 19175423, 19177215, 19183359, 19185279, 19185375, 19248863, 19699455, 19701375, 19701471, 19707519, 19707615, 19709535, 19773147, 20749919, 23901791, 23901915]
def frontier0_2 : List Mask := [33554431, 58720255, 66977791]
def frontier1_0 : List Mask := [127, 223, 575, 607, 731, 1615, 3599, 4687, 5663, 5723, 37451, 262687, 262735, 262747, 263695, 263755, 265735, 266767, 266827, 267803, 299593, 787975, 787979, 2363915, 2363977]
def frontier1_1 : List Mask := [65535, 114687, 294911, 303103, 374783, 392959, 794623, 825343, 851711, 900863, 1839103, 1842943, 1867391, 1875583, 1875679, 2367487, 2398207, 2424575, 2473727, 2889727, 2916095, 2924287, 2948735, 2995967, 2997983, 3939967, 3940063, 3964479, 3972703, 7094015, 7110271, 7124735, 7126655, 7126751, 7190239, 8142399, 8142431, 19174399, 19175167, 19177087, 19177183, 19248863, 19699327, 19699423, 19701343, 19773147, 20749903, 23901791, 23901915]
def frontier1_2 : List Mask := [4194303, 16580607, 19922943, 20840447, 24969215, 25018367, 33357567, 57524223, 58572543]
def frontier2_0 : List Mask := [127, 223, 3647, 3663, 5695, 5727, 5851, 7711, 37455, 37595, 38491, 262719, 262735, 262875, 265735, 267807, 267867, 299593, 787975, 788043, 792091, 2363919, 2363977, 2364955, 2889227]
def frontier2_1 : List Mask := [65535, 114687, 294911, 311295, 374783, 802815, 827391, 833535, 917247, 1839103, 1851135, 1867391, 1875711, 1883775, 1883871, 2375679, 2400255, 2406399, 2490111, 2891775, 2897919, 2922495, 2948863, 2998015, 3940095, 3948159, 3948255, 3964479, 3972735, 3972831, 3980895, 7110399, 7126783, 7143039, 7190271, 7192287, 8142399, 8142431, 19174399, 19177215, 19183359, 19185279, 19185375, 19248863, 19699455, 19701375, 19701471, 19707519, 19707615, 19709535, 19773147, 20749903, 23901791, 23901915]
def frontier2_2 : List Mask := [2097151, 16547839, 19398655, 20774911, 20824063, 24952831, 33357439, 57522175, 58572511]
def frontier3_0 : List Mask := [255, 639, 735, 3647, 3663, 13887, 13919, 14043, 15903, 37455, 37595, 46683, 262719, 262751, 262875, 263759, 265743, 266831, 275999, 276059, 299595, 787983, 788043, 790023, 800283, 2363919, 2363979, 2373147, 2396745, 2889227]
def frontier3_1 : List Mask := [131071, 327679, 376831, 819199, 827391, 899071, 1839103, 1867519, 1875711, 1900159, 1949407, 2392063, 2400255, 2471935, 2891775, 2922495, 3014399, 3940095, 3964543, 3972735, 3972831, 7092223, 7143167, 7192319, 8142463, 8142559, 8158783, 8175199, 19174399, 19177215, 19201663, 19248895, 19250911, 19699455, 19701375, 19701471, 19773151, 20749903, 23901823, 23901919, 23903839, 23967451]
def frontier3_2 : List Mask := [2097151, 7340031, 8257535, 16547839, 16645887, 19398655, 20750335, 23986175, 25034495, 33357439, 57522175, 57540351, 58572511]
def candidates : List Triple := [(0, 13, 26), (0, 14, 25), (0, 16, 23), (0, 17, 22), (0, 22, 17), (0, 23, 16), (0, 25, 14), (0, 26, 13), (1, 12, 26), (1, 14, 24), (1, 15, 23), (1, 17, 21), (1, 21, 17), (1, 23, 15), (1, 24, 14), (1, 26, 12), (2, 12, 25), (2, 13, 24), (2, 15, 22), (2, 16, 21), (2, 21, 16), (2, 22, 15), (2, 24, 13), (2, 25, 12), (3, 10, 26), (3, 11, 25), (3, 16, 20), (3, 17, 19), (3, 19, 17), (3, 20, 16), (3, 25, 11), (3, 26, 10), (4, 9, 26), (4, 11, 24), (4, 15, 20), (4, 17, 18), (4, 18, 17), (4, 20, 15), (4, 24, 11), (4, 26, 9), (5, 9, 25), (5, 10, 24), (5, 15, 19), (5, 16, 18), (5, 18, 16), (5, 19, 15), (5, 24, 10), (5, 25, 9), (6, 10, 23), (6, 11, 22), (6, 13, 20), (6, 14, 19), (6, 19, 14), (6, 20, 13), (6, 22, 11), (6, 23, 10), (7, 9, 23), (7, 11, 21), (7, 12, 20), (7, 14, 18), (7, 18, 14), (7, 20, 12), (7, 21, 11), (7, 23, 9), (8, 9, 22), (8, 10, 21), (8, 12, 19), (8, 13, 18), (8, 18, 13), (8, 19, 12), (8, 21, 10), (8, 22, 9), (9, 4, 26), (9, 5, 25), (9, 7, 23), (9, 8, 22), (9, 22, 8), (9, 23, 7), (9, 25, 5), (9, 26, 4), (10, 3, 26), (10, 5, 24), (10, 6, 23), (10, 8, 21), (10, 21, 8), (10, 23, 6), (10, 24, 5), (10, 26, 3), (11, 3, 25), (11, 4, 24), (11, 6, 22), (11, 7, 21), (11, 21, 7), (11, 22, 6), (11, 24, 4), (11, 25, 3), (12, 1, 26), (12, 2, 25), (12, 7, 20), (12, 8, 19), (12, 19, 8), (12, 20, 7), (12, 25, 2), (12, 26, 1), (13, 0, 26), (13, 2, 24), (13, 6, 20), (13, 8, 18), (13, 18, 8), (13, 20, 6), (13, 24, 2), (13, 26, 0), (14, 0, 25), (14, 1, 24), (14, 6, 19), (14, 7, 18), (14, 18, 7), (14, 19, 6), (14, 24, 1), (14, 25, 0), (15, 1, 23), (15, 2, 22), (15, 4, 20), (15, 5, 19), (15, 19, 5), (15, 20, 4), (15, 22, 2), (15, 23, 1), (16, 0, 23), (16, 2, 21), (16, 3, 20), (16, 5, 18), (16, 18, 5), (16, 20, 3), (16, 21, 2), (16, 23, 0), (17, 0, 22), (17, 1, 21), (17, 3, 19), (17, 4, 18), (17, 18, 4), (17, 19, 3), (17, 21, 1), (17, 22, 0), (18, 4, 17), (18, 5, 16), (18, 7, 14), (18, 8, 13), (18, 13, 8), (18, 14, 7), (18, 16, 5), (18, 17, 4), (19, 3, 17), (19, 5, 15), (19, 6, 14), (19, 8, 12), (19, 12, 8), (19, 14, 6), (19, 15, 5), (19, 17, 3), (20, 3, 16), (20, 4, 15), (20, 6, 13), (20, 7, 12), (20, 12, 7), (20, 13, 6), (20, 15, 4), (20, 16, 3), (21, 1, 17), (21, 2, 16), (21, 7, 11), (21, 8, 10), (21, 10, 8), (21, 11, 7), (21, 16, 2), (21, 17, 1), (22, 0, 17), (22, 2, 15), (22, 6, 11), (22, 8, 9), (22, 9, 8), (22, 11, 6), (22, 15, 2), (22, 17, 0), (23, 0, 16), (23, 1, 15), (23, 6, 10), (23, 7, 9), (23, 9, 7), (23, 10, 6), (23, 15, 1), (23, 16, 0), (24, 1, 14), (24, 2, 13), (24, 4, 11), (24, 5, 10), (24, 10, 5), (24, 11, 4), (24, 13, 2), (24, 14, 1), (25, 0, 14), (25, 2, 12), (25, 3, 11), (25, 5, 9), (25, 9, 5), (25, 11, 3), (25, 12, 2), (25, 14, 0), (26, 0, 13), (26, 1, 12), (26, 3, 10), (26, 4, 9), (26, 9, 4), (26, 10, 3), (26, 12, 1), (26, 13, 0)]
theorem candidates_legal : candidates.all legal = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_0 : row 127 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_1 : row 223 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_2 : row 575 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_3 : row 607 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_4 : row 731 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_5 : row 1567 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_6 : row 1615 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_7 : row 1627 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_8 : row 3599 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_9 : row 4639 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_10 : row 4687 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_11 : row 4699 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_12 : row 5647 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_13 : row 5659 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_14 : row 5707 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_15 : row 37451 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_16 : row 262687 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_17 : row 262735 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_18 : row 262747 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_19 : row 263695 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_20 : row 263707 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_21 : row 263755 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_22 : row 265735 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_23 : row 266767 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_24 : row 266779 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_25 : row 266827 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_26 : row 267787 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_27 : row 299593 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_28 : row 787975 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_29 : row 787979 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_30 : row 2363915 frontier0_2 frontier0_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row0_31 : row 2363977 frontier0_2 frontier0_1 candidates = true := by decide

theorem allRows0 :
    frontier0_0.all (fun a => row a frontier0_2 frontier0_1 candidates) = true := by
  simp only [frontier0_0, List.all_cons, List.all_nil, row0_0, row0_1, row0_2, row0_3, row0_4, row0_5, row0_6, row0_7, row0_8, row0_9, row0_10, row0_11, row0_12, row0_13, row0_14, row0_15, row0_16, row0_17, row0_18, row0_19, row0_20, row0_21, row0_22, row0_23, row0_24, row0_25, row0_26, row0_27, row0_28, row0_29, row0_30, row0_31, Bool.and_self]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_0 : row 127 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_1 : row 223 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_2 : row 575 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_3 : row 607 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_4 : row 731 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_5 : row 1615 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_6 : row 3599 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_7 : row 4687 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_8 : row 5663 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_9 : row 5723 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_10 : row 37451 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_11 : row 262687 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_12 : row 262735 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_13 : row 262747 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_14 : row 263695 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_15 : row 263755 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_16 : row 265735 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_17 : row 266767 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_18 : row 266827 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_19 : row 267803 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_20 : row 299593 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_21 : row 787975 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_22 : row 787979 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_23 : row 2363915 frontier1_2 frontier1_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row1_24 : row 2363977 frontier1_2 frontier1_1 candidates = true := by decide

theorem allRows1 :
    frontier1_0.all (fun a => row a frontier1_2 frontier1_1 candidates) = true := by
  simp only [frontier1_0, List.all_cons, List.all_nil, row1_0, row1_1, row1_2, row1_3, row1_4, row1_5, row1_6, row1_7, row1_8, row1_9, row1_10, row1_11, row1_12, row1_13, row1_14, row1_15, row1_16, row1_17, row1_18, row1_19, row1_20, row1_21, row1_22, row1_23, row1_24, Bool.and_self]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_0 : row 127 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_1 : row 223 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_2 : row 3647 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_3 : row 3663 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_4 : row 5695 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_5 : row 5727 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_6 : row 5851 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_7 : row 7711 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_8 : row 37455 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_9 : row 37595 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_10 : row 38491 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_11 : row 262719 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_12 : row 262735 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_13 : row 262875 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_14 : row 265735 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_15 : row 267807 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_16 : row 267867 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_17 : row 299593 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_18 : row 787975 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_19 : row 788043 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_20 : row 792091 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_21 : row 2363919 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_22 : row 2363977 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_23 : row 2364955 frontier2_2 frontier2_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row2_24 : row 2889227 frontier2_2 frontier2_1 candidates = true := by decide

theorem allRows2 :
    frontier2_0.all (fun a => row a frontier2_2 frontier2_1 candidates) = true := by
  simp only [frontier2_0, List.all_cons, List.all_nil, row2_0, row2_1, row2_2, row2_3, row2_4, row2_5, row2_6, row2_7, row2_8, row2_9, row2_10, row2_11, row2_12, row2_13, row2_14, row2_15, row2_16, row2_17, row2_18, row2_19, row2_20, row2_21, row2_22, row2_23, row2_24, Bool.and_self]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_0 : row 255 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_1 : row 639 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_2 : row 735 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_3 : row 3647 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_4 : row 3663 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_5 : row 13887 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_6 : row 13919 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_7 : row 14043 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_8 : row 15903 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_9 : row 37455 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_10 : row 37595 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_11 : row 46683 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_12 : row 262719 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_13 : row 262751 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_14 : row 262875 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_15 : row 263759 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_16 : row 265743 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_17 : row 266831 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_18 : row 275999 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_19 : row 276059 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_20 : row 299595 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_21 : row 787983 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_22 : row 788043 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_23 : row 790023 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_24 : row 800283 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_25 : row 2363919 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_26 : row 2363979 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_27 : row 2373147 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_28 : row 2396745 frontier3_2 frontier3_1 candidates = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row3_29 : row 2889227 frontier3_2 frontier3_1 candidates = true := by decide

theorem allRows3 :
    frontier3_0.all (fun a => row a frontier3_2 frontier3_1 candidates) = true := by
  simp only [frontier3_0, List.all_cons, List.all_nil, row3_0, row3_1, row3_2, row3_3, row3_4, row3_5, row3_6, row3_7, row3_8, row3_9, row3_10, row3_11, row3_12, row3_13, row3_14, row3_15, row3_16, row3_17, row3_18, row3_19, row3_20, row3_21, row3_22, row3_23, row3_24, row3_25, row3_26, row3_27, row3_28, row3_29, Bool.and_self]

end FlagshipFinite
