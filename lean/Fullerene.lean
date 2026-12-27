namespace Fullerene

/-!
Pure-core representation of planar cubic (5,6)-fullerenes, 128-bit edge masks,
facial rotation validation, and kernel-checked exhaustive perfect-matching trees.
-/

structure Mask128 where
  lo : UInt64
  hi : UInt64
  deriving Repr, DecidableEq, Inhabited

def Mask128.empty : Mask128 := ⟨0, 0⟩

def Mask128.beq (a b : Mask128) : Bool :=
  a.lo == b.lo && a.hi == b.hi

def Mask128.bit (i : Nat) : Mask128 :=
  if i < 64 then ⟨(1 : UInt64) <<< i.toUInt64, 0⟩
  else ⟨0, (1 : UInt64) <<< (i - 64).toUInt64⟩

def Mask128.has (m : Mask128) (i : Nat) : Bool :=
  if i < 64 then m.lo.toBitVec.getLsbD i
  else m.hi.toBitVec.getLsbD (i - 64)

def Mask128.or (a b : Mask128) : Mask128 := ⟨a.lo ||| b.lo, a.hi ||| b.hi⟩
def Mask128.and (a b : Mask128) : Mask128 := ⟨a.lo &&& b.lo, a.hi &&& b.hi⟩
def Mask128.xor (a b : Mask128) : Mask128 := ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩
def Mask128.diff (a b : Mask128) : Mask128 := ⟨a.lo &&& (~~~b.lo), a.hi &&& (~~~b.hi)⟩

def Mask128.isEmpty (a : Mask128) : Bool := a.lo == 0 && a.hi == 0
def Mask128.disjoint (a b : Mask128) : Bool := (a.and b).isEmpty
def Mask128.intersects (a b : Mask128) : Bool := !(a.disjoint b)
def Mask128.subset (a b : Mask128) : Bool := (a.diff b).isEmpty

def Mask128.set (m : Mask128) (i : Nat) : Mask128 := m.or (Mask128.bit i)

def Mask128.ofList (es : List Nat) : Mask128 :=
  es.foldl (fun acc e => acc.set e) Mask128.empty

/-- Fast kernel 64-bit SWAR popcount. -/
def popcount64 (x : UInt64) : Nat :=
  let m1 : UInt64 := 0x5555555555555555
  let m2 : UInt64 := 0x3333333333333333
  let m4 : UInt64 := 0x0f0f0f0f0f0f0f0f
  let x := x - ((x >>> 1) &&& m1)
  let x := (x &&& m2) + ((x >>> 2) &&& m2)
  let x := (x + (x >>> 4)) &&& m4
  let x := x + (x >>> 8)
  let x := x + (x >>> 16)
  let x := x + (x >>> 32)
  (x &&& 0x7f).toNat

def Mask128.popcount (m : Mask128) : Nat :=
  popcount64 m.lo + popcount64 m.hi

def Mask128.toListLoop (m : Mask128) : Nat → Nat → List Nat
  | _, 0 => []
  | i, fuel + 1 =>
    if m.has i then i :: m.toListLoop (i + 1) fuel
    else m.toListLoop (i + 1) fuel

def Mask128.toList (m : Mask128) (edgeCount : Nat) : List Nat :=
  m.toListLoop 0 edgeCount

theorem beq_eq_iff (a b : Mask128) : Mask128.beq a b = true ↔ a = b := by
  cases a; cases b
  simp [Mask128.beq]

theorem popcount_empty : Mask128.empty.popcount = 0 := by decide

theorem has_empty (i : Nat) : Mask128.empty.has i = false := by
  simp [Mask128.empty, Mask128.has]

theorem has_or (a b : Mask128) (i : Nat) :
    (a.or b).has i = (a.has i || b.has i) := by
  simp only [Mask128.or, Mask128.has]
  split <;> simp [BitVec.getLsbD_or]

theorem has_and (a b : Mask128) (i : Nat) :
    (a.and b).has i = (a.has i && b.has i) := by
  simp only [Mask128.and, Mask128.has]
  split <;> simp [BitVec.getLsbD_and]

theorem u64_bit_getLsbD (k j : Nat) (hk : k < 64) (hj : j < 64) :
    ((1 : UInt64) <<< k.toUInt64).toBitVec.getLsbD j = decide (j = k) := by
  have hsh : ((1 : UInt64) <<< k.toUInt64).toBitVec = (1 : BitVec 64) <<< k := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  rw [hsh, BitVec.getLsbD_shiftLeft]
  by_cases hjk : j < k
  · simp [hjk, hj, show j ≠ k by omega]
  · simp only [hj, decide_true, Bool.true_and, hjk]
    have : decide (j - k = 0) = decide (j = k) := by
      apply decide_eq_decide.mpr; omega
    simpa using this

theorem has_bit_iff (x i : Nat) (hx : x < 128) (hi : i < 128) :
    (Mask128.bit x).has i = decide (i = x) := by
  simp only [Mask128.bit, Mask128.has]
  split <;> rename_i hi64 <;> split <;> rename_i hx64
  · exact u64_bit_getLsbD x i hx64 hi64
  · simp [show i ≠ x by omega]
  · simp [show i ≠ x by omega]
  · have h := u64_bit_getLsbD (x - 64) (i - 64) (by omega) (by omega)
    have hiff : decide (i - 64 = x - 64) = decide (i = x) := by
      apply decide_eq_decide.mpr; omega
    rw [h, hiff]

theorem has_bit_self (i : Nat) (hi : i < 128) :
    (Mask128.bit i).has i = true := by
  simp [has_bit_iff i i hi hi]

theorem has_bit_ne {x i : Nat} (hx : x < 128) (hi : i < 128) (hne : i ≠ x) :
    (Mask128.bit x).has i = false := by
  simp [has_bit_iff x i hx hi, hne]

theorem has_set_self (m : Mask128) (i : Nat) (hi : i < 128) :
    (m.set i).has i = true := by
  rw [Mask128.set, has_or, has_bit_self i hi, Bool.or_true]

theorem has_set_mono (m : Mask128) (i j : Nat) (h : m.has j = true) :
    (m.set i).has j = true := by
  rw [Mask128.set, has_or, h, Bool.true_or]

theorem has_diff (a b : Mask128) (i : Nat) (hi : i < 128) :
    (a.diff b).has i = (a.has i && !b.has i) := by
  simp only [Mask128.diff, Mask128.has]
  split <;> rename_i h
  · simp [h]
  · have h2 : i - 64 < 64 := by omega
    simp [h2]

theorem mask_eq_of_has {a b : Mask128} (h : ∀ i, i < 128 → a.has i = b.has i) : a = b := by
  cases a with | mk alo ahi =>
  cases b with | mk blo bhi =>
  congr 1
  · apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 := h i (by omega)
    simpa [Mask128.has, hi] using h1
  · apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 := h (i + 64) (by omega)
    have hne : ¬ (i + 64 < 64) := by omega
    simpa [Mask128.has, hne] using h1

theorem isEmpty_iff (a : Mask128) : a.isEmpty = true ↔ ∀ i, i < 128 → a.has i = false := by
  constructor
  · intro he i hi
    simp only [Mask128.isEmpty, Bool.and_eq_true, beq_iff_eq] at he
    simp [Mask128.has, he.1, he.2]
  · intro h
    have heq : a = Mask128.empty := mask_eq_of_has (fun i hi => by rw [h i hi, has_empty])
    subst heq; decide

theorem isEmpty_eq_false_iff (a : Mask128) : a.isEmpty = false ↔ ∃ i, i < 128 ∧ a.has i = true := by
  constructor
  · intro hf
    apply Classical.byContradiction
    intro hnone
    have hall : ∀ i, i < 128 → a.has i = false := fun i hi => by
      cases h : a.has i
      · rfl
      · exact absurd ⟨i, hi, h⟩ hnone
    have ht := (isEmpty_iff a).mpr hall
    simp [hf] at ht
  · rintro ⟨i, hi, ht⟩
    cases h : a.isEmpty
    · rfl
    · have := (isEmpty_iff a).mp h i hi
      simp [ht] at this

theorem subset_has (a b : Mask128) (i : Nat) (hi : i < 128)
    (hs : a.subset b = true) (ha : a.has i = true) : b.has i = true := by
  have hd := (isEmpty_iff (a.diff b)).mp hs i hi
  rw [has_diff a b i hi, ha, Bool.true_and] at hd
  cases hb : b.has i
  · simp [hb] at hd
  · rfl

theorem disjoint_has (a b : Mask128) (i : Nat) (hi : i < 128)
    (hd : a.disjoint b = true) (ha : a.has i = true) : b.has i = false := by
  have h0 := (isEmpty_iff (a.and b)).mp hd i hi
  rw [has_and, ha, Bool.true_and] at h0
  exact h0

theorem intersects_iff (a b : Mask128) :
    a.intersects b = true ↔ ∃ i, i < 128 ∧ a.has i = true ∧ b.has i = true := by
  simp only [Mask128.intersects, Mask128.disjoint, Bool.not_eq_true']
  rw [isEmpty_eq_false_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [has_and, Bool.and_eq_true] at h
    exact ⟨i, hi, h.1, h.2⟩
  · rintro ⟨i, hi, ha, hb⟩
    exact ⟨i, hi, by rw [has_and, ha, hb]; rfl⟩

theorem disjoint_of_forall (a b : Mask128)
    (h : ∀ i, i < 128 → a.has i = true → b.has i = false) : a.disjoint b = true := by
  unfold Mask128.disjoint
  apply (isEmpty_iff _).mpr
  intro i hi
  rw [has_and]
  cases ha : a.has i
  · simp
  · rw [h i hi ha]; rfl

theorem subset_set_of_has (a b : Mask128) (e : Nat) (he : e < 128)
    (hs : a.subset b = true) (hb : b.has e = true) : (a.set e).subset b = true := by
  unfold Mask128.subset
  apply (isEmpty_iff _).mpr
  intro i hi
  rw [has_diff _ _ i hi, Mask128.set, has_or]
  cases hbi : b.has i
  · have hai : a.has i = false := by
      cases ha : a.has i
      · rfl
      · have := subset_has a b i hi hs ha; simp [hbi] at this
    have hne : i ≠ e := by intro heq; subst heq; simp [hb] at hbi
    simp [hai, has_bit_ne he hi hne]
  · simp

def setAll (base : Mask128) (es : List Nat) : Mask128 :=
  es.foldl (fun acc x => acc.set x) base

theorem mem_setAll_has (base : Mask128) (es : List Nat) (i : Nat) (hi : i < 128)
    (hes : ∀ x ∈ es, x < 128) :
    (setAll base es).has i = true ↔ base.has i = true ∨ i ∈ es := by
  induction es generalizing base with
  | nil => simp [setAll]
  | cons x xs ih =>
    simp only [setAll, List.foldl_cons] at *
    have hx : x < 128 := hes x (by simp)
    rw [ih (base.set x) (fun y hy => hes y (by simp [hy]))]
    rw [Mask128.set, has_or, has_bit_iff x i hx hi]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, or_assoc]

theorem disjoint_setAll_of_disjoint (a b : Mask128) (es : List Nat)
    (hes : ∀ e ∈ es, e < 128 ∧ b.has e = false)
    (hd : a.disjoint b = true) : (setAll a es).disjoint b = true := by
  apply disjoint_of_forall
  intro i hi hsi
  rcases (mem_setAll_has a es i hi (fun x hx => (hes x hx).1)).mp hsi with ha | hm
  · exact disjoint_has a b i hi hd ha
  · exact (hes i hm).2

/-!
Planar cubic fullerene rotation-system validation.
-/

def findSlot (triple : Nat × Nat × Nat) (target : Nat) : Option Nat :=
  if triple.1 == target then some 0
  else if triple.2.1 == target then some 1
  else if triple.2.2 == target then some 2
  else none

def getSlot (triple : Nat × Nat × Nat) : Nat → Nat
  | 0 => triple.1
  | 1 => triple.2.1
  | _ => triple.2.2

def traceDart (rot : Array (Nat × Nat × Nat)) (startU startK : Nat) : List Nat :=
  let v := getSlot (rot.getD startU (0, 0, 0)) startK
  let step := match findSlot (rot.getD v (0, 0, 0)) startU with
    | none => (0, 0)
    | some back => (v, (back + 2) % 3)
  let rec go (cu ck : Nat) (acc : List Nat) (fuel : Nat) : List Nat :=
    match fuel with
    | 0 => acc.reverse
    | fuel + 1 =>
      if cu == startU && ck == startK then acc.reverse
      else
        let nv := getSlot (rot.getD cu (0, 0, 0)) ck
        match findSlot (rot.getD nv (0, 0, 0)) cu with
        | none => []
        | some back => go nv ((back + 2) % 3) (cu :: acc) fuel
  go step.1 step.2 [startU] 12

def markFaceDarts (rot : Array (Nat × Nat × Nat)) (head : Nat) : List Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], s => s
  | [a], s =>
    match findSlot (rot.getD a (0, 0, 0)) head with
    | some slot => (a, slot) :: s
    | none => s
  | a :: b :: rest, s =>
    let s' := match findSlot (rot.getD a (0, 0, 0)) b with
      | some slot => (a, slot) :: s
      | none => s
    markFaceDarts rot head (b :: rest) s'

def extractFacesFuel (n : Nat) (rot : Array (Nat × Nat × Nat)) :
    Nat → Nat → Nat → List (Nat × Nat) → List (List Nat) → List (List Nat)
  | 0, _, _, _, faces => faces.reverse
  | fuel + 1, u, k, seen, faces =>
    if u >= n then faces.reverse
    else if k >= 3 then extractFacesFuel n rot fuel (u + 1) 0 seen faces
    else
      let dart := (u, k)
      if seen.contains dart then extractFacesFuel n rot fuel u (k + 1) seen faces
      else
        let cyc := traceDart rot u k
        let seen' := match cyc with
          | [] => seen
          | h :: _ => markFaceDarts rot h cyc seen
        extractFacesFuel n rot fuel u (k + 1) seen' (cyc :: faces)

def extractFaces (n : Nat) (rot : Array (Nat × Nat × Nat)) : List (List Nat) :=
  extractFacesFuel n rot (4 * n + 4) 0 0 [] []

def validRotBasic (n : Nat) (rot : Array (Nat × Nat × Nat)) : Bool :=
  rot.size == n &&
  (List.range n).all (fun u =>
    let t := rot.getD u (0, 0, 0)
    t.1 < n && t.2.1 < n && t.2.2 < n &&
    t.1 != u && t.2.1 != u && t.2.2 != u &&
    t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2 &&
    (findSlot (rot.getD t.1 (0, 0, 0)) u).isSome &&
    (findSlot (rot.getD t.2.1 (0, 0, 0)) u).isSome &&
    (findSlot (rot.getD t.2.2 (0, 0, 0)) u).isSome)

def validEdgesMatchRot (n : Nat) (rot : Array (Nat × Nat × Nat)) (edges : Array (Nat × Nat)) : Bool :=
  2 * edges.size == 3 * n &&
  edges.toList.all (fun e =>
    e.1 < e.2 && e.2 < n &&
    (findSlot (rot.getD e.1 (0, 0, 0)) e.2).isSome &&
    (findSlot (rot.getD e.2 (0, 0, 0)) e.1).isSome) &&
  (List.range edges.size).all (fun i =>
    (List.range i).all (fun j =>
      edges.getD i (0, 0) != edges.getD j (0, 0)))

def validFaceTurn (rot : Array (Nat × Nat × Nat)) (f : List Nat) : Bool :=
  let n := f.length
  (n == 5 || n == 6) &&
  (List.range n).all (fun i =>
    let a := f.getD i 0
    let b := f.getD ((i + 1) % n) 0
    let c := f.getD ((i + 2) % n) 0
    match findSlot (rot.getD b (0, 0, 0)) a with
    | none => false
    | some back => getSlot (rot.getD b (0, 0, 0)) ((back + 2) % 3) == c)

def dartInFace (f : List Nat) (u v : Nat) : Bool :=
  let n := f.length
  (List.range n).any (fun i =>
    f.getD i 0 == u && f.getD ((i + 1) % n) 0 == v)

def validFacesList (n : Nat) (rot : Array (Nat × Nat × Nat)) (faces : List (List Nat)) : Bool :=
  faces.length == n / 2 + 2 &&
  faces.countP (fun f => f.length == 5) == 12 &&
  faces.countP (fun f => f.length == 6) == n / 2 - 10 &&
  faces.all (fun f => validFaceTurn rot f) &&
  (List.range n).all (fun u =>
    let t := rot.getD u (0, 0, 0)
    [t.1, t.2.1, t.2.2].all (fun v =>
      faces.countP (fun f => dartInFace f u v) == 1))

def validFullereneWithFaces (n : Nat) (rot : Array (Nat × Nat × Nat))
    (edges : Array (Nat × Nat)) (faces : List (List Nat)) : Bool :=
  n >= 20 && n % 2 == 0 &&
  validRotBasic n rot &&
  validEdgesMatchRot n rot edges &&
  validFacesList n rot faces

def edgeInFace (f : List Nat) (u v : Nat) : Bool :=
  dartInFace f u v || dartInFace f v u

def countE55WithFaces (edges : Array (Nat × Nat)) (faces : List (List Nat)) : Nat :=
  let pents := faces.filter (fun f => f.length == 5)
  edges.toList.countP (fun e =>
    pents.countP (fun f => edgeInFace f e.1 e.2) == 2)

def edgeTouches (e : Nat × Nat) (u : Nat) : Bool := e.1 == u || e.2 == u

def incidentEdges (edges : Array (Nat × Nat)) (u : Nat) : List Nat :=
  (List.range edges.size).filter (fun ei => edgeTouches (edges.getD ei (0, 0)) u)

/-- A mask `m` is a valid perfect matching (within `0..edges.size-1`) if every vertex has degree `1`. -/
def isPM (n : Nat) (edges : Array (Nat × Nat)) (m : Mask128) : Bool :=
  (List.range n).all (fun u =>
    let deg := (List.range edges.size).countP (fun ei =>
      m.has ei && edgeTouches (edges.getD ei (0, 0)) u)
    deg == 1)

def isForcingSet (pms : List Mask128) (target s : Mask128) : Bool :=
  s.subset target &&
  pms.all (fun m => (s.subset m) == (Mask128.beq m target))

def isAntiForcingSet (pms : List Mask128) (target s : Mask128) : Bool :=
  s.disjoint target &&
  pms.all (fun m => (s.disjoint m) == (Mask128.beq m target))

def isCompleteForcingSet (pms : List Mask128) (s : Mask128) : Bool :=
  pms.all (fun m =>
    pms.all (fun n =>
      !((m.and s).subset n) || Mask128.beq m n))

/-!
Kernel-checked exhaustive search tree proving completeness of a perfect-matching list.
-/
inductive PMTree where
  | leaf (m : Mask128)
  | dead (u : Nat)
  | branch (u : Nat) (e1 : Nat) (t1 : PMTree) (e2 : Nat) (t2 : PMTree) (e3 : Nat) (t3 : PMTree)
  deriving Repr, Inhabited

def collectPMTree : PMTree → List Mask128
  | .leaf m => [m]
  | .dead _ => []
  | .branch _ _ t1 _ t2 _ t3 => collectPMTree t1 ++ collectPMTree t2 ++ collectPMTree t3

def boundedMask (m : Nat) (x : Mask128) : Bool :=
  (List.range 128).all (fun i => i < m || !x.has i)

theorem boundedMask_lt (k : Nat) (c : Mask128)
    (hb : boundedMask k c = true) (e : Nat) (he : c.has e = true) : e < k := by
  simp only [boundedMask, List.all_eq_true, Bool.or_eq_true, List.mem_range,
             decide_eq_true_eq, Bool.not_eq_true'] at hb
  by_cases hlt : e < 128
  · exact (hb e hlt).resolve_right (by simp [he])
  · simp only [Mask128.has, show ¬ e < 64 by omega, ↓reduceIte] at he
    rw [BitVec.getLsbD_of_ge _ _ (by omega)] at he
    cases he

theorem antiForcing_hits_diff (pms : List Mask128) (m n s : Mask128)
    (hs : isAntiForcingSet pms m s = true)
    (hn : n ∈ pms) (hne : Mask128.beq n m = false) :
    (n.diff m).intersects s = true := by
  simp only [isAntiForcingSet, Bool.and_eq_true, List.all_eq_true] at hs
  have hns : (s.disjoint n == Mask128.beq n m) = true := hs.2 n hn
  have hnd : s.disjoint n = false := by
    rw [beq_iff_eq] at hns
    rw [hns, hne]
  obtain ⟨e, he, hand⟩ := (isEmpty_eq_false_iff (s.and n)).mp hnd
  rw [has_and, Bool.and_eq_true] at hand
  rw [intersects_iff]
  refine ⟨e, he, ?_, hand.1⟩
  rw [has_diff n m e he, hand.2, disjoint_has s m e he hs.1 hand.1]
  rfl

def checkPMTree (n : Nat) (edges : Array (Nat × Nat)) (forcedIn forcedOut : Mask128) : PMTree → Bool
  | .leaf m =>
    isPM n edges m && forcedIn.beq m && forcedOut.disjoint m &&
    boundedMask edges.size m
  | .dead u =>
    u < n &&
    (let inc := incidentEdges edges u
     inc.all (fun ei => forcedOut.has ei) ||
     inc.any (fun e1 => inc.any (fun e2 => e1 != e2 && forcedIn.has e1 && forcedIn.has e2)))
  | .branch u e1 t1 e2 t2 e3 t3 =>
    let inc := incidentEdges edges u
    u < n &&
    inc.length == 3 &&
    inc.contains e1 && inc.contains e2 && inc.contains e3 &&
    e1 != e2 && e1 != e3 && e2 != e3 &&
    checkPMTree n edges (forcedIn.set e1) (setAll forcedOut [e2, e3]) t1 &&
    checkPMTree n edges (forcedIn.set e2) (setAll forcedOut [e1, e3]) t2 &&
    checkPMTree n edges (forcedIn.set e3) (setAll forcedOut [e1, e2]) t3

theorem nodup_filter_aux {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter_aux p as h.2⟩
    · exact nodup_filter_aux p as h.2

theorem isPM_deg_one (n : Nat) (edges : Array (Nat × Nat)) (m : Mask128) (u : Nat)
    (hu : u < n) (hm : isPM n edges m = true) :
    (incidentEdges edges u).countP (fun ei => m.has ei) = 1 := by
  simp only [isPM, List.all_eq_true, List.mem_range, beq_iff_eq] at hm
  have h := hm u hu
  rw [← h]
  simp only [incidentEdges, List.countP_filter]

theorem countP_ge_two_of_mem_ne {α : Type} [DecidableEq α] (p : α → Bool)
    (xs : List α) (hnd : xs.Nodup) (a b : α)
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b)
    (hpa : p a = true) (hpb : p b = true) :
    2 ≤ xs.countP p := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at ha hb
    simp only [List.countP_cons]
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact absurd rfl hne
    · have hpos : 0 < xs.countP p := List.countP_pos_iff.mpr ⟨b, hb', hpb⟩
      rw [hpa]; simp only [ite_true]; omega
    · have hpos : 0 < xs.countP p := List.countP_pos_iff.mpr ⟨a, ha', hpa⟩
      rw [hpb]; simp only [ite_true]; omega
    · have h2 := ih hnd.2 ha' hb'
      cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact h2
      · exact Nat.le_succ_of_le h2

theorem perm_of_nodup_len_three {α : Type} [DecidableEq α]
    (xs : List α) (e1 e2 e3 : α)
    (hnd : xs.Nodup) (hlen : xs.length = 3)
    (h1 : e1 ∈ xs) (h2 : e2 ∈ xs) (h3 : e3 ∈ xs)
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) :
    List.Perm xs [e1, e2, e3] := by
  have hnd3 : ([e1, e2, e3] : List α).Nodup := by simp [h12, h13, h23]
  have hsub : ∀ x ∈ xs, x ∈ ([e1, e2, e3] : List α) := by
    intro x hx
    apply Classical.byContradiction
    intro hc
    have hnd4 : (x :: [e1, e2, e3]).Nodup := List.nodup_cons.mpr ⟨hc, hnd3⟩
    have hinc : ∀ y ∈ x :: [e1, e2, e3], y ∈ xs := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ∀ (a b : List α), a.Nodup → (∀ y ∈ a, y ∈ b) → a.length ≤ b.length := by
      intro a b ha hinc
      induction a generalizing b with
      | nil => simp
      | cons z zs ih =>
        rw [List.nodup_cons] at ha
        have hz : z ∈ b := hinc z (by simp)
        have hlen_er : (b.erase z).length = b.length - 1 := List.length_erase_of_mem hz
        have hsub_er : ∀ y ∈ zs, y ∈ b.erase z := fun y hy =>
          List.mem_erase_of_ne (fun (heq : y = z) => ha.1 (heq ▸ hy)) |>.mpr (hinc y (by simp [hy]))
        have hrec := ih (b.erase z) ha.2 hsub_er
        have hpos : 0 < b.length := List.length_pos_of_mem hz
        simp only [List.length_cons]; omega
    have := hcard (x :: [e1, e2, e3]) xs hnd4 hinc
    simp [hlen] at this
  exact (List.perm_ext_iff_of_nodup hnd hnd3).mpr (fun x => ⟨hsub x, fun hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption⟩)

/-- Exhaustive completeness of `checkPMTree` for any graph with `edges.size ≤ 128`. -/
theorem checkPMTree_complete (n : Nat) (edges : Array (Nat × Nat))
    (hm_bound : edges.size ≤ 128)
    (hv_bound : ∀ i, i < edges.size → (edges.getD i (0, 0)).1 < n)
    (forcedIn forcedOut : Mask128) (t : PMTree)
    (ht : checkPMTree n edges forcedIn forcedOut t = true)
    (m : Mask128)
    (hpm : isPM n edges m = true)
    (hhi : ∀ i, i ≥ edges.size → m.has i = false)
    (hin : forcedIn.subset m = true)
    (hout : forcedOut.disjoint m = true) :
    m ∈ collectPMTree t := by
  induction t generalizing forcedIn forcedOut with
  | leaf lf =>
    simp only [checkPMTree, boundedMask, Bool.and_eq_true, Bool.or_eq_true,
               List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.not_eq_true',
               beq_eq_iff] at ht
    obtain ⟨⟨⟨hlf_pm, hlf_eq⟩, _⟩, hlf_bd⟩ := ht
    subst hlf_eq
    have heq : m = forcedIn := mask_eq_of_has (fun i hi => by
      by_cases hlt : i < edges.size
      · cases hfi : forcedIn.has i
        · cases hmi : m.has i
          · rfl
          · exfalso
            let u := (edges.getD i (0, 0)).1
            have hu : u < n := hv_bound i hlt
            have hdeg_f := isPM_deg_one n edges forcedIn u hu hlf_pm
            have hdeg_m := isPM_deg_one n edges m u hu hpm
            have hi_mem : i ∈ incidentEdges edges u := by
              simp only [incidentEdges, List.mem_filter, List.mem_range, edgeTouches,
                         Bool.or_eq_true, beq_iff_eq]
              exact ⟨hlt, Or.inl rfl⟩
            obtain ⟨j, hj_mem, hfj⟩ := List.countP_pos_iff.mp (show 0 < (incidentEdges edges u).countP (fun ei => forcedIn.has ei) by omega)
            have hj_lt : j < 128 := by simp only [incidentEdges, List.mem_filter, List.mem_range] at hj_mem; omega
            have hmj := subset_has forcedIn m j hj_lt hin hfj
            have hne : i ≠ j := by intro heq; subst heq; simp [hfi] at hfj
            have hnd := nodup_filter_aux (fun ei => edgeTouches (edges.getD ei (0, 0)) u) (List.range edges.size) List.nodup_range
            have hge := countP_ge_two_of_mem_ne (fun ei => m.has ei) (incidentEdges edges u) hnd i j hi_mem hj_mem hne hmi hmj
            omega
        · exact subset_has forcedIn m i hi hin hfi
      · have h2 : forcedIn.has i = false := (hlf_bd i hi).resolve_left hlt
        rw [hhi i (by omega), h2])
    simp [collectPMTree, heq]
  | dead u =>
    simp only [checkPMTree, Bool.and_eq_true, Bool.or_eq_true,
               List.all_eq_true, List.any_eq_true, bne_iff_ne, decide_eq_true_eq] at ht
    obtain ⟨hu, hall | ⟨e1, he1, e2, he2, ⟨hne, hi1⟩, hi2⟩⟩ := ht
    · have h1 := isPM_deg_one n edges m u hu hpm
      have hz : (incidentEdges edges u).countP (fun ei => m.has ei) = 0 := by
        rw [List.countP_eq_zero]
        intro ei hei
        have he_lt : ei < 128 := by simp only [incidentEdges, List.mem_filter, List.mem_range] at hei; omega
        have ho := hall ei hei
        have hmf := disjoint_has forcedOut m ei he_lt hout ho
        simp [hmf]
      omega
    · have h1 := isPM_deg_one n edges m u hu hpm
      have he1_lt : e1 < 128 := by simp only [incidentEdges, List.mem_filter, List.mem_range] at he1; omega
      have he2_lt : e2 < 128 := by simp only [incidentEdges, List.mem_filter, List.mem_range] at he2; omega
      have hm1 := subset_has forcedIn m e1 he1_lt hin hi1
      have hm2 := subset_has forcedIn m e2 he2_lt hin hi2
      have hnd := nodup_filter_aux (fun ei => edgeTouches (edges.getD ei (0, 0)) u) (List.range edges.size) List.nodup_range
      have hge := countP_ge_two_of_mem_ne (fun ei => m.has ei) (incidentEdges edges u) hnd e1 e2 he1 he2 hne hm1 hm2
      omega
  | branch u e1 t1 e2 t2 e3 t3 ih1 ih2 ih3 =>
    simp only [checkPMTree, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
               List.contains_eq_mem, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, hlen⟩, he1⟩, he2⟩, he3⟩, h12⟩, h13⟩, h23⟩, ht1⟩, ht2⟩, ht3⟩ := ht
    have hlt1 : e1 < 128 := by simp only [incidentEdges, List.mem_filter, List.mem_range] at he1; omega
    have hlt2 : e2 < 128 := by simp only [incidentEdges, List.mem_filter, List.mem_range] at he2; omega
    have hlt3 : e3 < 128 := by simp only [incidentEdges, List.mem_filter, List.mem_range] at he3; omega
    have hdeg := isPM_deg_one n edges m u hu hpm
    have hnd := nodup_filter_aux (fun ei => edgeTouches (edges.getD ei (0, 0)) u) (List.range edges.size) List.nodup_range
    have hp := perm_of_nodup_len_three (incidentEdges edges u) e1 e2 e3 hnd hlen he1 he2 he3 h12 h13 h23
    rw [hp.countP_eq] at hdeg
    simp only [List.countP_cons, List.countP_nil] at hdeg
    have hcases : (m.has e1 = true ∧ m.has e2 = false ∧ m.has e3 = false) ∨
                  (m.has e2 = true ∧ m.has e1 = false ∧ m.has e3 = false) ∨
                  (m.has e3 = true ∧ m.has e1 = false ∧ m.has e2 = false) := by
      cases hb1 : m.has e1 <;> cases hb2 : m.has e2 <;> cases hb3 : m.has e3 <;> simp_all
    simp only [collectPMTree, List.mem_append]
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h3, h1, h2⟩
    · left; left
      exact ih1 _ _ ht1
        (subset_set_of_has forcedIn m e1 hlt1 hin h1)
        (disjoint_setAll_of_disjoint forcedOut m [e2, e3] (by simp [hlt2, hlt3, h2, h3]) hout)
    · left; right
      exact ih2 _ _ ht2
        (subset_set_of_has forcedIn m e2 hlt2 hin h2)
        (disjoint_setAll_of_disjoint forcedOut m [e1, e3] (by simp [hlt1, hlt3, h1, h3]) hout)
    · right
      exact ih3 _ _ ht3
        (subset_set_of_has forcedIn m e3 hlt3 hin h3)
        (disjoint_setAll_of_disjoint forcedOut m [e1, e2] (by simp [hlt1, hlt2, h1, h2]) hout)

end Fullerene
