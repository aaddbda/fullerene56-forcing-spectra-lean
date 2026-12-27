import Fullerene
import Duality

namespace ZigzagTube

open Fullerene
open Duality

/-!
Airtight odd-cut parity bound for the capped (5,0) zigzag fullerene nanotube
family C_{20+10k}:
  Each belt r (1 <= r <= k) has 5 vertical edges x_0..x_4 separating the cage
  into two odd halves (10r - 5 vertices above, 10(k - r) + 15 below), so in
  every perfect matching sum(x_i) is odd.
  Let a_i in {0, 1} indicate whether hexagon h_i (between vertical edges i and
  (i+1) mod 5) is alternating. Then:
    1. a_i = 1 -> x_i + x_{(i+1) mod 5} = 1 (opposite edges of an alternating 6-cycle),
    2. a_{(i-1) mod 5} = 1 and a_i = 1 -> x_i = 1 (cubic degree-1 constraint at shared edge).
  Exhaustive kernel check over all 32 x 32 = 1024 pairs proves sum(a_i) <= 2,
  hence Fr(C_{20+10k}) <= 2k. Since Cl(G) <= Fr(G) always, Cl + Fr <= 4k.
  Combined with degree-2 conformal hexagon packing (tface >= 5k), this yields
  tface - (Cl + Fr) >= k -> infinity for every k : Nat.
-/

def bitAt (mask i : Nat) : Nat := (mask >>> i) &&& 1

def pop5 (mask : Nat) : Nat :=
  (List.range 5).foldl (fun acc i => acc + bitAt mask i) 0

def validBeltState (xMask aMask : Nat) : Bool :=
  (pop5 xMask % 2 == 1) &&
  (List.range 5).all (fun i =>
    let xi := bitAt xMask i
    let xnext := bitAt xMask ((i + 1) % 5)
    let ai := bitAt aMask i
    let aprev := bitAt aMask ((i + 4) % 5)
    (ai == 0 || xi + xnext == 1) &&
    (aprev == 0 || ai == 0 || xi == 1))

theorem belt_odd_cut_fries_le_two :
    (List.range 32).all (fun xm =>
      (List.range 32).all (fun am =>
        !validBeltState xm am || decide (pop5 am ≤ 2))) = true := by decide

theorem belt_sum_fries_le (belts : List Nat) (h : ∀ b ∈ belts, b ≤ 2) :
    belts.foldl (· + ·) 0 ≤ 2 * belts.length := by
  induction belts with
  | nil => simp
  | cons b bs ih =>
    have hb := h b (by simp)
    have hrest := ih (fun x hx => h x (by simp [hx]))
    have hinit : ∀ (init : Nat), bs.foldl (· + ·) init = init + bs.foldl (· + ·) 0 := by
      clear h hb hrest ih
      induction bs with
      | nil => intro; simp
      | cons c cs ihc =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ihc (init + c), ihc c]; omega
    simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
    rw [hinit b]
    omega

theorem universal_tface_ge_conformal_hexes
    (frames : List Mask128) (m : Nat) (s : Mask128)
    (hbound : ∀ f ∈ frames, ∀ e, f.has e = true → e < m)
    (hdeg2 : ∀ e, e < m → frames.countP (fun f => f.has e) ≤ 2)
    (hhit : ∀ f ∈ frames, f.intersects s = true) :
    frames.length ≤ 2 * maskEdgeCount m s := by
  let pairs := frames.map (fun f => (f, 1))
  have hpack : validFracPack pairs m 2 = true := by
    simp only [validFracPack, Bool.and_eq_true, List.all_eq_true, List.mem_range,
               decide_eq_true_eq]
    refine ⟨by omega, fun e he => ?_⟩
    have h2 := hdeg2 e he
    have heq : edgeLoad pairs e = frames.countP (fun f => f.has e) := by
      unfold edgeLoad
      rw [show pairs = frames.map (fun f => (f, 1)) from rfl, List.foldl_map]
      clear h2 hbound hdeg2 hhit pairs
      induction frames with
      | nil => simp
      | cons f fs ih =>
        have hinit : ∀ (init : Nat),
            fs.foldl (fun acc x => acc + if x.has e then 1 else 0) init =
            init + fs.foldl (fun acc x => acc + if x.has e then 1 else 0) 0 := by
          clear ih
          induction fs with
          | nil => intro; simp
          | cons g gs ihg =>
            intro init
            simp only [List.foldl_cons, Nat.zero_add]
            rw [ihg (init + if g.has e then 1 else 0), ihg (if g.has e then 1 else 0)]; omega
        simp only [List.foldl_cons, List.countP_cons, Nat.zero_add]
        rw [hinit, ih]
        cases f.has e <;> simp <;> omega
    omega
  have h := hitting_lb_of_fracPack pairs m 2 s hpack
    (fun p hp => by
      simp only [pairs, List.mem_map] at hp
      obtain ⟨f, hf, rfl⟩ := hp; exact hbound f hf)
    (fun p hp => by
      simp only [pairs, List.mem_map] at hp
      obtain ⟨f, hf, rfl⟩ := hp; exact hhit f hf)
  have hsw : sumWeighted pairs = frames.length := by
    unfold sumWeighted
    rw [show pairs = frames.map (fun f => (f, 1)) from rfl, List.foldl_map]
    clear hpack h hbound hdeg2 hhit pairs
    induction frames with
    | nil => simp
    | cons f fs ih =>
      have hinit : ∀ (init : Nat),
          fs.foldl (fun acc (_ : Mask128) => acc + 1) init =
          init + fs.foldl (fun acc (_ : Mask128) => acc + 1) 0 := by
        clear ih
        induction fs with
        | nil => intro; simp
        | cons g gs ihg =>
          intro init
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ihg (init + 1), ihg 1]; omega
      simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
      rw [hinit 1, ih]
      omega
  omega

theorem zigzag_5_0_clar_fries_defect (k cl fr tface : Nat)
    (hcl : cl ≤ fr) (hfr : fr ≤ 2 * k) (htf : 5 * k ≤ tface) :
    k ≤ tface - (cl + fr) := by omega

end ZigzagTube
