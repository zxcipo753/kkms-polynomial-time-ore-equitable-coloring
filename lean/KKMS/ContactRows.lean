module

public import KKMS.LargeBlocks

@[expose] public section

/-! Color-indexed contact lists for the large-palette step. A test
against one or two permitted endpoints first rejects a longer list. -/

namespace KKMS.ContactRows

open Finset SimpleGraph Imbalance ImbalanceRegular LargeBlocks DenseLift

variable {n r : ℕ}

abbrev Coloring (n r : ℕ) := Fin n → Fin r
abbrev Row (n r : ℕ) := Fin r → Finset (Fin n)

def group (f : Coloring n r) : List (Fin n) → Row n r
  | [] => fun _ => ∅
  | x :: xs =>
    let row := group f xs
    Function.update row (f x) (insert x (row (f x)))

theorem group_spec (f : Coloring n r) (l : List (Fin n)) (i : Fin r) :
    group f l i = l.toFinset.filter (fun x => f x = i) := by
  induction l with
  | nil => simp [group]
  | cons x xs ih =>
    by_cases he : i = f x
    · subst i
      simp [group,filter_insert,ih]
    · simp [group,Function.update_of_ne he,filter_insert,Ne.symm he,ih]

def get {α : Type} (a : Vector α n) (x : Fin n) : α := a[x.val]'x.isLt

lemma get_ofFn {α : Type} (f : Fin n → α) : get (Vector.ofFn f) = f := by
  funext x
  simp [get]

def limited (C E : Finset (Fin n)) : Bool :=
  if C.card ≤ E.card then decide (C ⊆ E) else false

lemma limited_spec (C E : Finset (Fin n)) : limited C E = true ↔ C ⊆ E := by
  unfold limited
  by_cases h : C.card ≤ E.card
  · rw [ite_eq_left h, decide_eq_true_eq]
  rw [ite_eq_right h]
  exact iff_of_false Bool.false_ne_true (fun e => h (card_le_card e))

lemma bool_eq {p q : Bool} (h : p = true ↔ q = true) : p = q := by
  cases p <;> cases q <;> simp_all

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (V : Finset (Fin n)) (f : Coloring n r)

def rows := get (Vector.ofFn fun x => group f ((nbrsIn G V x).sort (· ≤ ·)))

lemma read (x : Fin n) (i : Fin r) :
    rows G V f x i = (nbrsIn G V x).filter (fun y => f y = i) := by
  unfold rows
  rw [get_ofFn, group_spec]
  ext y
  simp

theorem total (ho : HasOreOn G V (2 * r)) :
    (∑ x ∈ V, ∑ i : Fin r, (rows G V f x i).card) ≤ V.card * (2 * r) := by
  calc _ = ∑ x ∈ V, degIn G V x := by
           apply sum_congr rfl
           intro x _
           simp only [read]
           have h := sum_card_fiberwise_eq_card_filter (s := nbrsIn G V x)
             (t := (univ : Finset (Fin r))) (g := f)
           simpa [degIn] using h
       _ ≤ ∑ _x ∈ V, 2 * r := by
           apply sum_le_sum
           intro x hx
           by_cases he : degIn G V x = 0
           · omega
           obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
           obtain ⟨hv,ha⟩ := (mem_nbrsIn G).mp hy
           have := ho x hx y hv ha
           omega
       _ = _ := by simp

theorem contacts (x v : Fin n) :
    (x ∈ V ∧ v ∈ V ∧ G.Adj x v ∧ limited (rows G V f x (f v)) {v} = true) ↔
      PointsTo G V f x v := by
  rw [limited_spec, read]
  unfold PointsTo
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · exact fun h w hw he => mem_singleton.mp (h (mem_filter.mpr ⟨hw,he⟩))
  · exact fun h w hw => mem_singleton.mpr (h w (mem_filter.mp hw).1 (mem_filter.mp hw).2)

lemma double (v x y : Fin n) (i : Fin r) :
    limited (rows G V f v i) {x,y} =
      decide (∀ w ∈ nbrsIn G V v, f w = i → w = x ∨ w = y) := by
  apply bool_eq
  rw [limited_spec, read, decide_eq_true_eq]
  constructor
  · intro h w hw he
    have hm := h (mem_filter.mpr ⟨hw,he⟩)
    simpa only [mem_insert, mem_singleton] using hm
  · intro h w hm
    simp only [mem_insert, mem_singleton]
    exact h w (mem_filter.mp hm).1 (mem_filter.mp hm).2

def missing (R : Fin n → Row n r) : Option (Coloring n r) :=
  (V.sort (· ≤ ·)).findSome? fun x =>
    ((List.finRange r).find? fun i =>
      decide (i ≠ f x ∧ R x i = ∅)).map fun i => Function.update f x i

lemma missing_eq : missing V f (rows G V f) = tryLocalMoveA G V r f := by
  have he (x : Fin n) (i : Fin r) :
      decide (i ≠ f x ∧ rows G V f x i = ∅) =
        decide (i ≠ f x ∧ ∀ y ∈ nbrsIn G V x, f y ≠ i) := by
    apply bool_eq
    rw [decide_eq_true_eq, decide_eq_true_eq, read]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h y hy e
      have hm : y ∈ (nbrsIn G V x).filter (fun w => f w = i) := mem_filter.mpr ⟨hy,e⟩
      rw [h] at hm
      exact notMem_empty y hm
    · intro h
      apply eq_empty_of_forall_notMem
      exact fun y hy => h y (mem_filter.mp hy).1 (mem_filter.mp hy).2
  simp only [missing, tryLocalMoveA, he]

def arc (R : Fin n → Row n r) (x v : Fin n) : Prop :=
  x ∈ V ∧ v ∈ V ∧ G.Adj x v ∧ limited (R x (f v)) {v} = true

instance (R : Fin n → Row n r) : DecidableRel (arc G V f R) := fun x v =>
  inferInstanceAs (Decidable (x ∈ V ∧ v ∈ V ∧ G.Adj x v ∧ limited (R x (f v)) {v} = true))

def incoming (R : Fin n → Row n r) := get (Vector.ofFn fun v =>
  (nbrsIn G V v).filter fun x => arc G V f R x v)

def outgoing (R : Fin n → Row n r) (x : Fin n) :=
  (nbrsIn G V x).filter fun v => arc G V f R x v

lemma incoming_eq : incoming G V f (rows G V f) = inNbrsDf G V f := by
  rw [incoming, get_ofFn]
  funext v
  ext x
  simp only [inNbrsDf,mem_filter,arc,contacts]

lemma outgoing_eq : outgoing G V f (rows G V f) = outNbrsDf G V f := by
  funext x
  ext v
  simp only [outgoing,outNbrsDf,mem_filter,arc,contacts]

def center (R : Fin n → Row n r) (incomingRows : Fin n → Finset (Fin n)) (v : Fin n) :
    Option (Coloring n r) :=
  let ins := (incomingRows v).sort (· ≤ ·)
  ins.findSome? fun x =>
    ins.findSome? fun y =>
      if x < y ∧ ¬ G.Adj x y then
        let colOpt :=
          if limited (R v (f x)) {x,y} then some (f x)
          else if limited (R v (f y)) {x,y} then some (f y)
          else none
        colOpt.map fun col =>
          Function.update (Function.update (Function.update f x (f v)) y (f v)) v col
      else none

lemma center_eq : center G f (rows G V f) (inNbrsDf G V f) = atCenter G V f := by
  funext v
  simp only [center, atCenter, double]

structure View (n r : ℕ) where
  first : Option (Coloring n r)
  ins : Fin n → Finset (Fin n)
  outs : Fin n → Finset (Fin n)
  check : Fin n → Option (Coloring n r)
  label : Fin n → Fin n

def indexed : View n r :=
  let R := rows G V f
  let I := incoming G V f R
  let labels := Vector.ofFn fun v => (insert v (I v)).min' ⟨v,mem_insert_self v _⟩
  ⟨missing V f R, I, outgoing G V f R, center G f R I, get labels⟩

def direct : View n r :=
  ⟨tryLocalMoveA G V r f, inNbrsDf G V f, outNbrsDf G V f, atCenter G V f, tag G V f⟩

theorem indexed_eq : indexed G V f = direct G V f := by
  have hlabels : get (Vector.ofFn fun v =>
      (insert v (inNbrsDf G V f v)).min' ⟨v,mem_insert_self v _⟩) = tag G V f :=
    get_ofFn (tag G V f)
  simp only [indexed, direct, missing_eq, incoming_eq, outgoing_eq, center_eq, hlabels]

def block (I : View n r) (v : Fin n) := insert v (I.ins v)

def probe (I : View n r) (v : Fin n) (k : Unit → Answer n r) : Answer n r :=
  match I.check v with
  | some g => (some g, none)
  | none => k ()

def front (I : View n r) (k : Unit → Answer n r) : Answer n r :=
  match I.first with
  | some g => (some g, none)
  | none =>
    let high := V.filter fun v => r < degIn G V v
    if h : high.Nonempty then probe I (high.min' h) (fun _ => (none, none)) else
    let full := V.filter fun v => r - 2 < (I.ins v).card
    if h : full.Nonempty then
      let v := full.min' h
      probe I v (fun _ => (none, some (block I v)))
    else k ()

def overlap (I : View n r) (u v : Fin n) : Answer n r :=
  probe I u fun _ =>
  probe I v fun _ =>
    let A := block I u
    let B := block I v
    let x := pick (A \ B) u
    let missed := B.filter fun w => ¬ G.Adj x w
    if hw : missed.Nonempty then
      let w := missed.min' hw
      let both := (A ∩ B) ∩ I.outs x ∩ I.outs w
      probe I (pick both x) (fun _ => (none, none))
    else (none, some (insert x B))

def launch (make : Coloring n r → View n r) : Answer n r :=
  if 6 ≤ r then
    let I := make f
    front G V I fun _ =>
      let crosses := fun v => (block I v).filter fun u => I.label u ≠ I.label v
      let bad := V.filter fun v => (crosses v).Nonempty
      if h : bad.Nonempty then
        let v := bad.min' h
        overlap G I (pick (crosses v) v) v
      else if hv : V.Nonempty then
        let v := V.min' hv
        let D := nbrsIn G V v \ I.outs v
        let x := pick D v
        let y := pick (D.erase x) v
        let z := pick ((block I x).erase x) v
        let J := make (swapColors f x z)
        front G V J fun _ => probe J y (fun _ => (none, none))
      else (none, none)
  else
    match tryLocalMoves G V r f with
    | some g => (some g, none)
    | none => (none, findRCliqueDegLe G V r)

def start := launch G V f (indexed G V)

set_option maxHeartbeats 600000 in
theorem start_eq : start G V f = LargeBlocks.start G V f := by
  unfold start
  have he : indexed G V (r := r) = direct G V := funext (indexed_eq G V)
  exact (congrArg (launch G V f) he).trans rfl

end KKMS.ContactRows
