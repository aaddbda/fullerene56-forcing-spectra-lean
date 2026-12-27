import Fullerene
import Duality

namespace Buckminster60

open Fullerene
open Duality

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def c60Rot : Array (Nat × Nat × Nat) := #[(4, 8, 1), (0, 11, 2), (1, 14, 3), (2, 17, 4), (3, 5, 0), (4, 19, 6), (5, 21, 7), (6, 24, 8), (7, 9, 0), (8, 25, 10), (9, 28, 11), (10, 12, 1), (11, 29, 13), (12, 32, 14), (13, 15, 2), (14, 33, 16), (15, 36, 17), (16, 18, 3), (17, 37, 19), (18, 20, 5), (19, 39, 21), (20, 22, 6), (21, 41, 23), (22, 43, 24), (23, 25, 7), (24, 26, 9), (25, 44, 27), (26, 46, 28), (27, 29, 10), (28, 30, 12), (29, 47, 31), (30, 49, 32), (31, 33, 13), (32, 34, 15), (33, 50, 35), (34, 52, 36), (35, 37, 16), (36, 38, 18), (37, 53, 39), (38, 40, 20), (39, 54, 41), (40, 42, 22), (41, 56, 43), (42, 44, 23), (43, 45, 26), (44, 57, 46), (45, 47, 27), (46, 48, 30), (47, 58, 49), (48, 50, 31), (49, 51, 34), (50, 59, 52), (51, 53, 35), (52, 54, 38), (53, 55, 40), (54, 59, 56), (55, 57, 42), (56, 58, 45), (57, 59, 48), (58, 55, 51)]
def c60Edges : Array (Nat × Nat) := #[(0, 4), (0, 8), (0, 1), (1, 11), (1, 2), (2, 14), (2, 3), (3, 17), (3, 4), (4, 5), (5, 19), (5, 6), (6, 21), (6, 7), (7, 24), (7, 8), (8, 9), (9, 25), (9, 10), (10, 28), (10, 11), (11, 12), (12, 29), (12, 13), (13, 32), (13, 14), (14, 15), (15, 33), (15, 16), (16, 36), (16, 17), (17, 18), (18, 37), (18, 19), (19, 20), (20, 39), (20, 21), (21, 22), (22, 41), (22, 23), (23, 43), (23, 24), (24, 25), (25, 26), (26, 44), (26, 27), (27, 46), (27, 28), (28, 29), (29, 30), (30, 47), (30, 31), (31, 49), (31, 32), (32, 33), (33, 34), (34, 50), (34, 35), (35, 52), (35, 36), (36, 37), (37, 38), (38, 53), (38, 39), (39, 40), (40, 54), (40, 41), (41, 42), (42, 56), (42, 43), (43, 44), (44, 45), (45, 57), (45, 46), (46, 47), (47, 48), (48, 58), (48, 49), (49, 50), (50, 51), (51, 59), (51, 52), (52, 53), (53, 54), (54, 55), (55, 59), (55, 56), (56, 57), (57, 58), (58, 59)]
def c60Hexes : List (List Nat) := [[0, 4, 5, 6, 7, 8], [0, 8, 9, 10, 11, 1], [1, 11, 12, 13, 14, 2], [2, 14, 15, 16, 17, 3], [3, 17, 18, 19, 5, 4], [6, 21, 22, 23, 24, 7], [9, 25, 26, 27, 28, 10], [12, 29, 30, 31, 32, 13], [15, 33, 34, 35, 36, 16], [18, 37, 38, 39, 20, 19], [20, 39, 40, 41, 22, 21], [23, 43, 44, 26, 25, 24], [27, 46, 47, 30, 29, 28], [31, 49, 50, 34, 33, 32], [35, 52, 53, 38, 37, 36], [40, 54, 55, 56, 42, 41], [42, 56, 57, 45, 44, 43], [45, 57, 58, 48, 47, 46], [48, 58, 59, 51, 50, 49], [51, 59, 55, 54, 53, 52]]
def c60Pents : List (List Nat) := [[0, 1, 2, 3, 4], [5, 19, 20, 21, 6], [7, 24, 25, 9, 8], [10, 28, 29, 12, 11], [13, 32, 33, 15, 14], [16, 36, 37, 18, 17], [22, 41, 42, 43, 23], [26, 44, 45, 46, 27], [30, 47, 48, 49, 31], [34, 50, 51, 52, 35], [38, 53, 54, 40, 39], [55, 59, 58, 57, 56]]
def c60HexF66 : List Mask128 := [
  ⟨8706, 0⟩, ⟨262154, 0⟩, ⟨8388648, 0⟩, ⟨268435616, 0⟩,
  ⟨8589935232, 0⟩, ⟨2336462217216, 0⟩, ⟨149533581639680, 0⟩, ⟨9570149216550912, 0⟩,
  ⟨612489549590822912, 0⟩, ⟨2305843052163366912, 0⟩, ⟨171798691840, 4⟩, ⟨10995116277760, 64⟩,
  ⟨703687441776640, 1024⟩, ⟨45035996273704960, 16384⟩, ⟨2882303761517117440, 262144⟩, ⟨0, 1048596⟩,
  ⟨0, 336⟩, ⟨0, 5376⟩, ⟨0, 86016⟩, ⟨0, 1376256⟩
]
def c60HexF56 : List Mask128 := [
  ⟨34817, 0⟩, ⟨1114116, 0⟩, ⟨35651600, 0⟩, ⟨1140850752, 0⟩,
  ⟨2147484928, 0⟩, ⟨549755834368, 0⟩, ⟨35184372744192, 0⟩, ⟨2251799834656768, 0⟩,
  ⟨144115188746944512, 0⟩, ⟨9223372058329612288, 0⟩, ⟨343597383680, 1⟩, ⟨23089744183296, 0⟩,
  ⟨1477743627730944, 0⟩, ⟨94575592174780416, 0⟩, ⟨6052837899185946624, 0⟩, ⟨0, 4194314⟩,
  ⟨0, 8388768⟩, ⟨0, 16779776⟩, ⟨0, 33595392⟩, ⟨0, 2752512⟩
]
def c60FriesPM : Mask128 := ⟨2928054621014598314, 1398100⟩
def c60FlipPMs : List Mask128 := [
  ⟨2928054621014624425, 1398100⟩, ⟨2928054621015450276, 1398100⟩, ⟨2928054621041861266, 1398100⟩, ⟨2928054621887013450, 1398100⟩,
  ⟨2928054614572148010, 1398100⟩, ⟨2928052834308215466, 1398100⟩, ⟨2927940271805702826, 1398100⟩, ⟨2920736271632704170, 1398100⟩,
  ⟨2459680260170719914, 1398100⟩, ⟨9845583627180843690, 1398100⟩, ⟨2928054792813290154, 1398097⟩, ⟨2928066715642503850, 1398036⟩,
  ⟨2928828677200552618, 1397076⟩, ⟨2977594216915673770, 1381716⟩, ⟨6098588758683427498, 1135956⟩, ⟨2928054621014598314, 4543818⟩,
  ⟨2928054621014598314, 9786532⟩, ⟨2928054621014598314, 18172500⟩, ⟨2928054621014598314, 34907476⟩, ⟨2928054621014598314, 2774356⟩
]
def c60ClarPM : Mask128 := ⟨2928054621014598314, 18172500⟩
def c60ClarHexes : List Nat := [2, 4, 5, 6, 13, 14, 15, 17]
def c60DualPack : List (Mask128 × Nat) := [(⟨34817, 0⟩, 2), (⟨1114116, 0⟩, 2), (⟨35651600, 0⟩, 2), (⟨1140850752, 0⟩, 2), (⟨2147484928, 0⟩, 2), (⟨549755834368, 0⟩, 2), (⟨35184372744192, 0⟩, 2), (⟨2251799834656768, 0⟩, 2), (⟨144115188746944512, 0⟩, 2), (⟨9223372058329612288, 0⟩, 2), (⟨343597383680, 1⟩, 2), (⟨23089744183296, 0⟩, 2), (⟨1477743627730944, 0⟩, 2), (⟨94575592174780416, 0⟩, 2), (⟨6052837899185946624, 0⟩, 2), (⟨0, 4194314⟩, 2), (⟨0, 8388768⟩, 2), (⟨0, 16779776⟩, 2), (⟨0, 33595392⟩, 2), (⟨0, 2752512⟩, 2), (⟨8706, 0⟩, 1), (⟨262154, 0⟩, 1), (⟨8388648, 0⟩, 1), (⟨268435616, 0⟩, 1), (⟨8589935232, 0⟩, 1), (⟨2336462217216, 0⟩, 1), (⟨149533581639680, 0⟩, 1), (⟨9570149216550912, 0⟩, 1), (⟨612489549590822912, 0⟩, 1), (⟨2305843052163366912, 0⟩, 1), (⟨171798691840, 4⟩, 1), (⟨10995116277760, 64⟩, 1), (⟨703687441776640, 1024⟩, 1), (⟨45035996273704960, 16384⟩, 1), (⟨2882303761517117440, 262144⟩, 1), (⟨0, 1048596⟩, 1), (⟨0, 336⟩, 1), (⟨0, 5376⟩, 1), (⟨0, 86016⟩, 1), (⟨0, 1376256⟩, 1)]
def c60TFaceSet : Mask128 := ⟨16369652950350463496, 66064449⟩

def sharesVert (a b : List Nat) : Bool := a.any (fun v => b.contains v)

def pairwiseDisjointHexes (hs : List Nat) : Bool :=
  (List.range hs.length).all (fun i =>
    (List.range i).all (fun j =>
      !sharesVert (c60Hexes.getD (hs.getD i 0) []) (c60Hexes.getD (hs.getD j 0) [])))

theorem c60_valid_ipr_fullerene :
    validFullereneWithFaces 60 c60Rot c60Edges (c60Pents ++ c60Hexes) = true ∧
    countE55WithFaces c60Edges (c60Pents ++ c60Hexes) = 0 := by decide

theorem c60_clar_eight_witness :
    isPM 60 c60Edges c60ClarPM = true ∧
    c60ClarHexes.length = 8 ∧
    pairwiseDisjointHexes c60ClarHexes = true ∧
    c60ClarHexes.all (fun h =>
      (c60HexF66.getD h Mask128.empty).subset c60ClarPM ||
      (c60HexF56.getD h Mask128.empty).subset c60ClarPM) = true := by decide

theorem c60_clar_upper_incidence :
    c60Hexes.all (fun h => c60Pents.countP (fun p => sharesVert h p) == 3) = true ∧
    c60Hexes.all (fun h => c60Pents.all (fun p =>
      !sharesVert h p || ((h.filter (fun v => p.contains v)).length == 2))) = true ∧
    c60Pents.all (fun p => p.length == 5) = true ∧
    c60Pents.length = 12 := by decide

theorem c60_fries_twenty_witness :
    isPM 60 c60Edges c60FriesPM = true ∧
    c60HexF66.length = 20 ∧
    c60HexF66.all (fun f => f.subset c60FriesPM) = true := by decide

theorem c60_forty_frames_conformal :
    c60FlipPMs.length = 20 ∧
    (List.range 20).all (fun h =>
      let nh := c60FlipPMs.getD h Mask128.empty
      let f66 := c60HexF66.getD h Mask128.empty
      let f56 := c60HexF56.getD h Mask128.empty
      isPM 60 c60Edges nh &&
      Mask128.beq (c60FriesPM.diff nh) f66 &&
      Mask128.beq (nh.diff c60FriesPM) f56) = true := by decide

theorem c60_tface_thirty_upper :
    maskEdgeCount 90 c60TFaceSet = 30 ∧
    isHittingSet (c60HexF66 ++ c60HexF56) c60TFaceSet = true := by decide

theorem c60_dual_pack_valid :
    validFracPack c60DualPack 90 2 = true ∧
    sumWeighted c60DualPack = 60 := by decide

theorem c60_tface_thirty_lower (s : Mask128)
    (hhit : isHittingSet (c60HexF66 ++ c60HexF56) s = true) :
    30 ≤ maskEdgeCount 90 s := by
  have hmem : ∀ p ∈ c60DualPack, p.1 ∈ c60HexF66 ++ c60HexF56 := by decide
  have hbd : ∀ p ∈ c60DualPack, ∀ e, p.1.has e = true → e < 90 := by
    intro p hp e he
    have hok : c60DualPack.all (fun q => boundedMask 90 q.1) = true := by decide
    simp only [List.all_eq_true, boundedMask, Bool.or_eq_true, List.mem_range,
               decide_eq_true_eq, Bool.not_eq_true'] at hok
    by_cases hlt : e < 128
    · exact (hok p hp e hlt).resolve_right (by simp [he])
    · simp only [Mask128.has, show ¬ e < 64 by omega, ↓reduceIte] at he
      rw [BitVec.getLsbD_of_ge _ _ (by omega)] at he
      cases he
  have hhp : ∀ p ∈ c60DualPack, p.1.intersects s = true := fun p hp => by
    simp only [isHittingSet, List.all_eq_true] at hhit
    exact hhit p.1 (hmem p hp)
  have h := hitting_lb_of_fracPack c60DualPack 90 2 s c60_dual_pack_valid.1 hbd hhp
  rw [c60_dual_pack_valid.2] at h
  omega

theorem c60_tface_gt_clar_plus_fries : 8 + 20 < 30 := by omega

def c60AF20Set : Mask128 := ⟨292805517187879253, 139810⟩
def c60AF20Tree : PMTree := (.branch 0 0 (.dead 0) 1 (.branch 1 2 (.dead 1) 3 (.branch 2 4 (.dead 2) 5 (.branch 3 6 (.dead 3) 7 (.branch 4 0 (.dead 4) 8 (.dead 4) 9 (.branch 21 12 (.dead 21) 36 (.dead 21) 37 (.branch 43 40 (.dead 43) 69 (.dead 43) 70 (.branch 46 46 (.dead 46) 73 (.dead 46) 74 (.branch 49 52 (.dead 49) 77 (.dead 49) 78 (.branch 52 58 (.dead 52) 81 (.dead 52) 82 (.branch 6 11 (.dead 5) 12 (.dead 6) 13 (.branch 9 16 (.dead 8) 17 (.dead 9) 18 (.branch 12 21 (.dead 11) 22 (.dead 12) 23 (.branch 15 26 (.dead 14) 27 (.dead 15) 28 (.branch 18 31 (.dead 17) 32 (.dead 18) 33 (.branch 20 34 (.dead 19) 35 (.branch 23 39 (.dead 22) 40 (.dead 23) 41 (.branch 25 17 (.dead 25) 42 (.dead 24) 43 (.branch 27 45 (.dead 26) 46 (.dead 27) 47 (.branch 29 22 (.dead 29) 48 (.dead 28) 49 (.branch 31 51 (.dead 30) 52 (.dead 31) 53 (.branch 33 27 (.dead 33) 54 (.dead 32) 55 (.branch 35 57 (.dead 34) 58 (.dead 35) 59 (.branch 37 32 (.dead 37) 60 (.dead 36) 61 (.branch 40 64 (.dead 39) 65 (.dead 40) 66 (.branch 42 67 (.dead 41) 68 (.branch 45 71 (.dead 44) 72 (.branch 48 75 (.dead 47) 76 (.branch 51 79 (.dead 50) 80 (.branch 54 65 (.dead 54) 83 (.dead 53) 84 (.leaf ⟨2928054621014598314, 1398100⟩)) 81 (.dead 51)) 77 (.dead 48)) 73 (.dead 45)) 69 (.dead 42))))))))))) 36 (.dead 20))))))))))))) 8 (.dead 3)) 6 (.dead 2)) 4 (.dead 1)) 2 (.dead 0))

theorem c60_fries_af20_unique :
    c60AF20Set.disjoint c60FriesPM = true ∧
    maskEdgeCount 90 c60AF20Set = 20 ∧
    checkPMTree 60 c60Edges Mask128.empty c60AF20Set c60AF20Tree = true ∧
    collectPMTree c60AF20Tree = [c60FriesPM] := by decide

theorem c60_fries_af_lb (s : Mask128)
    (hhit : ∀ f ∈ c60HexF56, f.intersects s = true) :
    20 ≤ maskEdgeCount 90 s := by
  have hpair : ∀ e, e < 90 → c60HexF56.countP (fun f => f.has e) ≤ 1 := by decide
  have hbd : ∀ f ∈ c60HexF56, ∀ e, f.has e = true → e < 90 := by
    intro f hf e he
    have hok : c60HexF56.all (fun c => boundedMask 90 c) = true := by decide
    simp only [List.all_eq_true, boundedMask, Bool.or_eq_true, List.mem_range,
               decide_eq_true_eq, Bool.not_eq_true'] at hok
    by_cases hlt : e < 128
    · exact (hok f hf e hlt).resolve_right (by simp [he])
    · simp only [Mask128.has, show ¬ e < 64 by omega, ↓reduceIte] at he
      rw [BitVec.getLsbD_of_ge _ _ (by omega)] at he
      cases he
  have h := hitting_lb_of_disjoint c60HexF56 90 s hbd hpair hhit
  have hlen : c60HexF56.length = 20 := by decide
  omega

end Buckminster60
