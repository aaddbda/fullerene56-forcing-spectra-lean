import Fullerene

namespace Duality

open Fullerene

/-!
Integer-scaled weak LP duality, fractional/disjoint frame packings, and
dual-LP-pruned branch-and-bound lower-bound trees (`HitLBTree`) for hitting sets.
Uses `List` throughout proof-facing helpers for crisp pure-Std Lean 4.36.0 proofs.
-/

def isHittingSet (clauses : List Mask128) (s : Mask128) : Bool :=
  clauses.all (fun c => c.intersects s)

def isHittingSetWith (clauses : List Mask128) (chosen : Mask128) : Bool :=
  clauses.all (fun c => c.intersects chosen)

/-- List of edge indices in `0..m-1` contained in mask `s`. -/
def maskEdgeCount (m : Nat) (s : Mask128) : Nat :=
  (List.range m).countP (fun e => s.has e)

def sumWeighted (pairs : List (Mask128 × Nat)) : Nat :=
  pairs.foldl (fun acc p => acc + p.2) 0

def edgeLoad (pairs : List (Mask128 × Nat)) (e : Nat) : Nat :=
  pairs.foldl (fun acc p => acc + if p.1.has e then p.2 else 0) 0

def validFracPack (pairs : List (Mask128 × Nat)) (m cap : Nat) : Bool :=
  cap > 0 &&
  (List.range m).all (fun e => edgeLoad pairs e ≤ cap)

def allFromClauses (pairs : List (Mask128 × Nat)) (clauses : List Mask128) : Bool :=
  pairs.all (fun p => clauses.any (fun c => Mask128.beq c p.1))

def allInRange (clauses : List Mask128) (m : Nat) : Bool :=
  clauses.all (fun c => (List.range m).any (fun e => c.has e))

theorem foldl_add_init {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem foldl_sum_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    xs.foldl (fun acc x => acc + f x) 0 ≤ xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init as f (f a), foldl_add_init as g (g a)]
    have ha := h a (by simp)
    have hrest := ih (fun x hx => h x (by simp [hx]))
    omega

theorem foldl_sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    xs.foldl (fun acc x => acc + ys.foldl (fun a2 y => a2 + f x y) 0) 0 =
    ys.foldl (fun acc y => acc + xs.foldl (fun a2 x => a2 + f x y) 0) 0 := by
  induction xs with
  | nil =>
    simp only [List.foldl_nil]
    induction ys with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.foldl_cons, Nat.zero_add]
      exact ihb
  | cons a as iha =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init as _ _]
    have hstep :
        ys.foldl (fun a2 y => a2 + f a y) 0 +
          ys.foldl (fun acc y => acc + as.foldl (fun a2 x => a2 + f x y) 0) 0 =
        ys.foldl (fun acc y => acc + (f a y + as.foldl (fun a2 x => a2 + f x y) 0)) 0 := by
      clear iha
      induction ys with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_init bs (fun y => f a y) (f a b),
            foldl_add_init bs (fun y => as.foldl (fun a2 x => a2 + f x y) 0) _,
            foldl_add_init bs (fun y => f a y + as.foldl (fun a2 x => a2 + f x y) 0) _]
        omega
    rw [iha, hstep]
    congr 1
    funext acc y
    rw [foldl_add_init as (fun x => f x y) (f a y)]

theorem foldl_const_mul {α : Type} (xs : List α) (p : α → Bool) (c : Nat) :
    xs.foldl (fun acc x => acc + if p x then c else 0) 0 = xs.countP p * c := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.countP_cons, Nat.zero_add]
    rw [foldl_add_init as _ _, ih]
    cases p a <;> simp [Nat.add_mul, Nat.add_comm]

theorem sum_ge_weight_if_hit (es : List Nat) (c s : Mask128) (w : Nat)
    (hhit : ∃ e ∈ es, c.has e = true ∧ s.has e = true) :
    w ≤ es.foldl (fun acc e => acc + if s.has e && c.has e then w else 0) 0 := by
  rw [foldl_const_mul]
  obtain ⟨e, he, hc, hs⟩ := hhit
  have hpos : 0 < es.countP (fun x => s.has x && c.has x) := by
    rw [List.countP_pos_iff]
    exact ⟨e, he, by simp [hs, hc]⟩
  calc w = 1 * w := by omega
    _ ≤ es.countP (fun x => s.has x && c.has x) * w := Nat.mul_le_mul_right w hpos

/-- Fundamental integer-scaled LP weak duality lower bound for hitting sets. -/
theorem hitting_lb_of_fracPack
    (pairs : List (Mask128 × Nat)) (m cap : Nat) (s : Mask128)
    (hpack : validFracPack pairs m cap = true)
    (hbound : ∀ p ∈ pairs, ∀ e, p.1.has e = true → e < m)
    (hhit : ∀ p ∈ pairs, p.1.intersects s = true) :
    sumWeighted pairs ≤ maskEdgeCount m s * cap := by
  simp only [validFracPack, Bool.and_eq_true, List.all_eq_true, List.mem_range,
             decide_eq_true_eq] at hpack
  obtain ⟨_, hcap⟩ := hpack
  have h1 :
      sumWeighted pairs ≤
      pairs.foldl
        (fun acc p => acc + (List.range m).foldl
          (fun a2 e => a2 + if s.has e && p.1.has e then p.2 else 0) 0) 0 := by
    unfold sumWeighted
    apply foldl_sum_le
    intro p hp
    have hint := hhit p hp
    rw [intersects_iff] at hint
    have hex : ∃ e ∈ List.range m, p.1.has e = true ∧ s.has e = true := by
      obtain ⟨e, _, hp1, hs1⟩ := hint
      exact ⟨e, List.mem_range.mpr (hbound p hp e hp1), hp1, hs1⟩
    exact sum_ge_weight_if_hit (List.range m) p.1 s p.2 hex
  have h2 :
      pairs.foldl
        (fun acc p => acc + (List.range m).foldl
          (fun a2 e => a2 + if s.has e && p.1.has e then p.2 else 0) 0) 0 =
      (List.range m).foldl
        (fun acc e => acc + pairs.foldl
          (fun a2 p => a2 + if s.has e && p.1.has e then p.2 else 0) 0) 0 :=
    foldl_sum_swap pairs (List.range m) (fun p e => if s.has e && p.1.has e then p.2 else 0)
  have h3 :
      (List.range m).foldl
        (fun acc e => acc + pairs.foldl
          (fun a2 p => a2 + if s.has e && p.1.has e then p.2 else 0) 0) 0 ≤
      (List.range m).foldl (fun acc e => acc + if s.has e then cap else 0) 0 := by
    apply foldl_sum_le
    intro e he
    have hlt : e < m := List.mem_range.mp he
    cases hse : s.has e
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
      have hz : ∀ (ps : List (Mask128 × Nat)), ps.foldl (fun a2 _ => a2) 0 = 0 := by
        intro ps; induction ps <;> simp [*]
      rw [hz]; omega
    · simp only [Bool.true_and, ite_true]
      exact hcap e hlt
  have h4 :
      (List.range m).foldl (fun acc e => acc + if s.has e then cap else 0) 0 =
      maskEdgeCount m s * cap :=
    foldl_const_mul (List.range m) (fun e => s.has e) cap
  omega

/-- Simplified corollary: hitting `k` pairwise edge-disjoint clauses costs at least `k` edges. -/
theorem hitting_lb_of_disjoint
    (disj : List Mask128) (m : Nat) (s : Mask128)
    (hbound : ∀ c ∈ disj, ∀ e, c.has e = true → e < m)
    (hpair : ∀ e, e < m → disj.countP (fun c => c.has e) ≤ 1)
    (hhit : ∀ c ∈ disj, c.intersects s = true) :
    disj.length ≤ maskEdgeCount m s := by
  let pairs := disj.map (fun c => (c, 1))
  have hpack : validFracPack pairs m 1 = true := by
    simp only [validFracPack, Bool.and_eq_true, List.all_eq_true, List.mem_range,
               decide_eq_true_eq]
    refine ⟨by omega, fun e he => ?_⟩
    have hle := hpair e he
    unfold edgeLoad
    rw [show pairs = disj.map (fun c => (c, 1)) from rfl, List.foldl_map]
    rw [foldl_const_mul disj (fun c => c.has e) 1, Nat.mul_one]
    exact hle
  have h := hitting_lb_of_fracPack pairs m 1 s hpack
    (fun p hp => by
      simp only [pairs, List.mem_map] at hp
      obtain ⟨c, hc, rfl⟩ := hp
      exact hbound c hc)
    (fun p hp => by
      simp only [pairs, List.mem_map] at hp
      obtain ⟨c, hc, rfl⟩ := hp
      exact hhit c hc)
  have hsw : sumWeighted pairs = disj.length := by
    unfold sumWeighted
    rw [show pairs = disj.map (fun c => (c, 1)) from rfl, List.foldl_map]
    clear hpack h hbound hpair hhit pairs
    induction disj with
    | nil => simp
    | cons c cs ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_init cs (fun _ => 1) 1, ih]
      omega
  omega

/-- Pure-kernel dual-pruned branch-and-bound lower bound tree for hitting sets. -/
inductive HitLBTree where
  | dualLeaf (pairs : List (Mask128 × Nat)) (cap : Nat)
  | branch (clause : Mask128) (kids : List (Nat × HitLBTree))
  deriving Repr, Inhabited

def validSubclause (clauses : List Mask128) (forb c : Mask128) : Bool :=
  clauses.any (fun orig => (orig.diff forb).beq c)

/-- Check `HitLBTree`: proves no hitting set `s` disjoint from `forb` has `maskEdgeCount m s ≤ budget`. -/
def checkHitLBTree (clauses : List Mask128) (m : Nat) (forb : Mask128) (budget : Nat) : HitLBTree → Bool
  | .dualLeaf pairs cap =>
    cap > 0 &&
    pairs.all (fun p => validSubclause clauses forb p.1) &&
    validFracPack pairs m cap &&
    budget * cap < sumWeighted pairs
  | .branch clause kids =>
    validSubclause clauses forb clause &&
    let es := clause.toList m
    kids.length == es.length &&
    (es.zip kids).all (fun ek =>
      match budget with
      | 0 => false
      | b + 1 =>
        ek.2.1 == ek.1 &&
        let prevEs := es.takeWhile (fun x => x != ek.1)
        let forb' := setAll forb prevEs
        let remClauses := clauses.filter (fun cl => !cl.has ek.1)
        checkHitLBTree remClauses m forb' b ek.2.2)

/-- Helper: `e ∈ c.toList m ↔ e < m ∧ c.has e = true`. -/
theorem mem_toListLoop (c : Mask128) (start fuel e : Nat) :
    e ∈ c.toListLoop start fuel ↔ start ≤ e ∧ e < start + fuel ∧ c.has e = true := by
  induction fuel generalizing start with
  | zero => simp only [Mask128.toListLoop, List.not_mem_nil, false_iff, not_and]; omega
  | succ k ih =>
    simp only [Mask128.toListLoop]
    split <;> rename_i hs
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨by omega, by omega, hs⟩
        · exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases he : e = start
        · left; exact he
        · right; exact ⟨by omega, by omega, h3⟩
    · simp only [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hne : e ≠ start := by intro heq; subst heq; exact absurd h3 (by simp [hs])
        exact ⟨by omega, by omega, h3⟩

theorem mem_toList (c : Mask128) (m e : Nat) :
    e ∈ c.toList m ↔ e < m ∧ c.has e = true := by
  simpa [Mask128.toList] using mem_toListLoop c 0 m e

/-- If a hitting set `s` is disjoint from `forb`, then removing `forb` preserves intersection. -/
theorem intersects_diff_of_disjoint {orig forb s : Mask128}
    (horig : orig.intersects s = true)
    (hdisj : forb.disjoint s = true) :
    (orig.diff forb).intersects s = true := by
  rw [intersects_iff] at horig ⊢
  obtain ⟨i, hi, ho, hs⟩ := horig
  refine ⟨i, hi, ?_, hs⟩
  rw [has_diff orig forb i hi, ho, Bool.true_and]
  have hf : forb.has i = false := by
    cases hfi : forb.has i
    · rfl
    · have := disjoint_has forb s i hi hdisj hfi; simp [hs] at this
  simp [hf]

theorem has_of_validSubclause {clauses : List Mask128} {m : Nat}
    {forb c : Mask128} (hbound : ∀ cl ∈ clauses, ∀ e, cl.has e = true → e < m)
    (hv : validSubclause clauses forb c = true) :
    (∀ e, c.has e = true → e < m) ∧
    (∀ s, (∀ cl ∈ clauses, cl.intersects s = true) → forb.disjoint s = true → c.intersects s = true) := by
  simp only [validSubclause, List.any_eq_true, beq_eq_iff] at hv
  obtain ⟨orig, horig, heq⟩ := hv
  subst heq
  constructor
  · intro e he
    by_cases hlt : e < 128
    · rw [has_diff orig forb e hlt, Bool.and_eq_true] at he
      exact hbound orig horig e he.1
    · simp only [Mask128.has, show ¬ e < 64 by omega, ↓reduceIte] at he
      rw [BitVec.getLsbD_of_ge _ _ (by omega)] at he
      cases he
  · intro s hhit hd
    exact intersects_diff_of_disjoint (hhit orig horig) hd

theorem maskEdgeCount_erase (m e : Nat) (hm : m ≤ 128) (he : e < m) (s : Mask128) (hs : s.has e = true) :
    maskEdgeCount m (s.diff (Mask128.bit e)) + 1 = maskEdgeCount m s := by
  unfold maskEdgeCount
  have he128 : e < 128 := by omega
  have hstep : ∀ xs : List Nat, (∀ x ∈ xs, x < 128) → xs.Nodup →
      xs.countP (fun x => (s.diff (Mask128.bit e)).has x) + (if e ∈ xs then 1 else 0) =
      xs.countP (fun x => s.has x) := by
    intro xs hxs hnd
    induction xs with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      have ha128 : a < 128 := hxs a (by simp)
      have hrest := ih (fun x hx => hxs x (by simp [hx])) hnd.2
      simp only [List.countP_cons, List.mem_cons]
      rw [has_diff s (Mask128.bit e) a ha128]
      by_cases hae : a = e
      · subst hae
        have hba := has_bit_self a ha128
        simp [hs, hba, hnd.1] at hrest ⊢
        omega
      · have hba := has_bit_ne he128 ha128 hae
        have hne' : ¬ (e = a) := fun h => hae h.symm
        simp [hba, hne'] at hrest ⊢
        omega
  have h := hstep (List.range m) (fun x hx => by have := List.mem_range.mp hx; omega) List.nodup_range
  simpa [List.mem_range.mpr he] using h

/-- Helper: first edge `e ∈ es` such that `s.has e = true`, guarantees `s` is disjoint from `es.takeWhile (· != e)`. -/
theorem first_hit_in_list (es : List Nat) (s : Mask128)
    (hex : ∃ e ∈ es, s.has e = true) :
    ∃ e ∈ es, s.has e = true ∧ ∀ x ∈ es.takeWhile (fun y => y != e), s.has x = false := by
  induction es with
  | nil => simp at hex
  | cons a as ih =>
    cases hsa : s.has a
    · obtain ⟨e, he, hse⟩ := hex
      have hne : e ≠ a := by intro heq; subst heq; simp [hsa] at hse
      have he' : e ∈ as := by simp only [List.mem_cons] at he; exact he.resolve_left hne
      obtain ⟨e', he', hse', htw⟩ := ih ⟨e, he', hse⟩
      refine ⟨e', List.mem_cons_of_mem a he', hse', ?_⟩
      have hane : (a != e') = true := by
        simp only [bne_iff_ne]; intro heq; subst heq; exact absurd hsa (by simp [hse'])
      simp only [List.takeWhile_cons, hane, ite_true, List.mem_cons]
      rintro x (rfl | hx)
      · exact hsa
      · exact htw x hx
    · refine ⟨a, List.mem_cons_self .., hsa, ?_⟩
      simp

theorem zip_lookup {α β : Type} (xs : List α) (ys : List β) (x : α)
    (hlen : ys.length = xs.length) (hx : x ∈ xs) :
    ∃ y, (x, y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨b, List.mem_cons_self ..⟩
      · obtain ⟨y, hy⟩ := ih bs hlen hx'
        exact ⟨y, List.mem_cons_of_mem (a, b) hy⟩

theorem mem_of_mem_takeWhile_aux {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : x ∈ xs.takeWhile p) : x ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.takeWhile_cons] at h
    split at h
    · simp only [List.mem_cons] at h ⊢
      rcases h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (ih h')
    · simp at h

/-- Main soundness theorem: a verified `HitLBTree` certifies `budget < maskEdgeCount m s`
    for every hitting set `s` disjoint from `forb`. -/
theorem hitLBTree_sound (clauses : List Mask128) (m : Nat) (hm : m ≤ 128)
    (hbound : ∀ cl ∈ clauses, ∀ e, cl.has e = true → e < m)
    (forb : Mask128) (budget : Nat) (t : HitLBTree)
    (ht : checkHitLBTree clauses m forb budget t = true)
    (s : Mask128)
    (hhit : ∀ cl ∈ clauses, cl.intersects s = true)
    (hdisj : forb.disjoint s = true) :
    budget < maskEdgeCount m s := by
  match t with
  | .dualLeaf pairs cap =>
    simp only [checkHitLBTree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨_, hpairs⟩, hpack⟩, hlt⟩ := ht
    have hpb : ∀ p ∈ pairs, ∀ e, p.1.has e = true → e < m := fun p hp =>
      (has_of_validSubclause hbound (hpairs p hp)).1
    have hph : ∀ p ∈ pairs, p.1.intersects s = true := fun p hp =>
      (has_of_validSubclause hbound (hpairs p hp)).2 s hhit hdisj
    have hdu := hitting_lb_of_fracPack pairs m cap s hpack hpb hph
    have hcap_pos : 0 < cap := by
      simp only [validFracPack, Bool.and_eq_true, decide_eq_true_eq] at hpack; exact hpack.1
    apply Classical.byContradiction
    intro hle
    have hle' : maskEdgeCount m s ≤ budget := Nat.le_of_not_lt hle
    have hmul : maskEdgeCount m s * cap ≤ budget * cap := Nat.mul_le_mul_right cap hle'
    omega
  | .branch clause kids =>
    match budget with
    | 0 =>
      simp only [checkHitLBTree, Bool.and_eq_true, List.all_eq_true] at ht
      obtain ⟨hsub, _, hkids⟩ := ht
      obtain ⟨hcb, hch⟩ := has_of_validSubclause hbound hsub
      have hcs := hch s hhit hdisj
      have hex : ∃ e ∈ clause.toList m, s.has e = true := by
        rw [intersects_iff] at hcs
        obtain ⟨e, _, hce, hse⟩ := hcs
        exact ⟨e, (mem_toList clause m e).mpr ⟨hcb e hce, hce⟩, hse⟩
      obtain ⟨e, he, _, _⟩ := first_hit_in_list (clause.toList m) s hex
      obtain ⟨kid, hmem⟩ := zip_lookup (clause.toList m) kids e (by simp_all) he
      exact absurd (hkids (e, kid) hmem) (by simp)
    | b + 1 =>
      simp only [checkHitLBTree, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ht
      obtain ⟨hsub, hlen, hkids⟩ := ht
      obtain ⟨hcb, hch⟩ := has_of_validSubclause hbound hsub
      have hcs := hch s hhit hdisj
      have hex : ∃ e ∈ clause.toList m, s.has e = true := by
        rw [intersects_iff] at hcs
        obtain ⟨e, _, hce, hse⟩ := hcs
        exact ⟨e, (mem_toList clause m e).mpr ⟨hcb e hce, hce⟩, hse⟩
      obtain ⟨e, he, hse, hprev⟩ := first_hit_in_list (clause.toList m) s hex
      obtain ⟨kid, hmem⟩ := zip_lookup (clause.toList m) kids e hlen he
      have hchild := (hkids (e, kid) hmem).2
      have he_lt : e < m := ((mem_toList clause m e).mp he).1
      have he128 : e < 128 := by omega
      let s' := s.diff (Mask128.bit e)
      let rem := clauses.filter (fun cl => !cl.has e)
      let forb' := setAll forb ((clause.toList m).takeWhile (fun x => x != e))
      have hrem_b : ∀ cl ∈ rem, ∀ x, cl.has x = true → x < m := fun cl hcl =>
        hbound cl (List.mem_filter.mp hcl).1
      have hrem_h : ∀ cl ∈ rem, cl.intersects s' = true := fun cl hcl => by
        have hmem_cl : cl ∈ clauses := (List.mem_filter.mp hcl).1
        have hne_e : cl.has e = false := by
          have := (List.mem_filter.mp hcl).2; simpa using this
        rw [intersects_iff]
        obtain ⟨i, hi, hci, hsi⟩ := (intersects_iff cl s).mp (hhit cl hmem_cl)
        have hie : i ≠ e := by intro heq; subst heq; simp [hne_e] at hci
        exact ⟨i, hi, hci, by rw [has_diff s (Mask128.bit e) i hi, hsi, has_bit_ne he128 hi hie]; rfl⟩
      have htw_lt : ∀ x ∈ (clause.toList m).takeWhile (fun y => y != e), x < 128 := by
        intro x hx
        have hxm : x ∈ clause.toList m := mem_of_mem_takeWhile_aux hx
        have := ((mem_toList clause m x).mp hxm).1; omega
      have hs'_disj : forb'.disjoint s' = true := by
        apply disjoint_of_forall
        intro i hi hfi
        rw [has_diff s (Mask128.bit e) i hi]
        cases hsi : s.has i
        · simp
        · exfalso
          rcases (mem_setAll_has forb _ i hi htw_lt).mp hfi with hf0 | hmtw
          · exact absurd (disjoint_has forb s i hi hdisj hf0) (by simp [hsi])
          · exact absurd (hprev i hmtw) (by simp [hsi])
      have hkid_mem : kid ∈ kids := (List.of_mem_zip hmem).2
      have _hsz : sizeOf kid.2 < sizeOf (HitLBTree.branch clause kids) := by
        have h1 : sizeOf kid < sizeOf kids := List.sizeOf_lt_of_mem hkid_mem
        have h2 : sizeOf kid.2 < sizeOf kid := by cases kid; simp only [Prod.mk.sizeOf_spec]; omega
        simp only [HitLBTree.branch.sizeOf_spec]
        omega
      have hlt_b : b < maskEdgeCount m s' :=
        hitLBTree_sound rem m hm hrem_b forb' b kid.2 hchild s' hrem_h hs'_disj
      have hcard : maskEdgeCount m s' + 1 = maskEdgeCount m s :=
        maskEdgeCount_erase m e hm he_lt s hse
      exact Nat.lt_of_lt_of_eq (Nat.succ_lt_succ hlt_b) hcard
termination_by sizeOf t
decreasing_by
  exact _hsz

end Duality
