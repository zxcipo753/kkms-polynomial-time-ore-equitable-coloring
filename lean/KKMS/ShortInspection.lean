module

public import KKMS.StrictCut
public import KKMS.DenseLift

@[expose] public section

/-! Section 5.3. The stack search can choose a different exchange from
the original scan. It has the same stopping condition and every successful
exchange satisfies the original cut potential and independence theorem. -/

namespace KKMS

open SimpleGraph Finset

namespace ShortStack

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

def EndAt (V A : Finset (Fin N)) (k : ℕ) (x y : Fin N) : Prop :=
  y ∈ V ∧ y ∉ A ∧ degIn G V y = k - 1 ∧ nbrsIn G A y = {x}

def Live (V A : Finset (Fin N)) (k : ℕ) (y z : Fin N) : Prop :=
  y ≠ z ∧ ¬ G.Adj y z ∧ ∃ x, degIn G V x = k ∧ EndAt G V A k x y ∧ EndAt G V A k x z

def Covers (V A : Finset (Fin N)) (k : ℕ) (stack : Finset (Fin N)) : Prop :=
  ∀ y z, Live G V A k y z → y ∈ stack ∨ z ∈ stack

variable {V A B S : Finset (Fin N)} {k : ℕ}

lemma init : Covers G V A k V := by
  rintro _ _ ⟨_, _, _, _, h, _⟩
  exact Or.inl h.1

lemma miss (h : Covers G V A k S) (u : Fin N)
    (hu : ∀ y z, Live G V A k y z → y ≠ u ∧ z ≠ u) :
    Covers G V A k (S.erase u) := by
  intro y z e
  exact (h y z e).imp (fun hy => mem_erase.mpr ⟨(hu y z e).1, hy⟩)
    (fun hz => mem_erase.mpr ⟨(hu y z e).2, hz⟩)

def touched (V A B : Finset (Fin N)) : Finset (Fin N) :=
  closedNbrsIn G V ((A \ B) ∪ (B \ A))

lemma untouched {x y : Fin N} (h : EndAt G V B k x y) (hn : y ∉ touched G V A B) :
    EndAt G V A k x y := by
  obtain ⟨hy, hyB, hd, hrow⟩ := h
  have hnot : y ∉ A := fun hyA => hn (mem_filter.mpr
    ⟨hy, Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hyA, hyB⟩)))⟩)
  refine ⟨hy, hnot, hd, ?_⟩
  rw [← hrow]
  ext w
  rw [mem_nbrsIn, mem_nbrsIn]
  constructor
  · rintro ⟨hw, e⟩
    refine ⟨?_, e⟩
    by_contra he
    exact hn (mem_filter.mpr ⟨hy, Or.inr ⟨w, mem_union.mpr
      (Or.inl (mem_sdiff.mpr ⟨hw, he⟩)), e.symm⟩⟩)
  · rintro ⟨hw, e⟩
    refine ⟨?_, e⟩
    by_contra he
    exact hn (mem_filter.mpr ⟨hy, Or.inr ⟨w, mem_union.mpr
      (Or.inr (mem_sdiff.mpr ⟨hw, he⟩)), e.symm⟩⟩)

/-- Lemma 5.3, also for the simultaneous three-vertex exchange. -/
theorem refresh (h : Covers G V A k S) (B : Finset (Fin N)) :
    Covers G V B k (S ∪ touched G V A B) := by
  intro y z e
  by_cases hy : y ∈ touched G V A B
  · exact Or.inl (mem_union.mpr (Or.inr hy))
  by_cases hz : z ∈ touched G V A B
  · exact Or.inr (mem_union.mpr (Or.inr hz))
  obtain ⟨hne, hna, x, hd, h1, h2⟩ := e
  exact (h y z ⟨hne, hna, x, hd, untouched G h1 hy, untouched G h2 hz⟩).imp
    (fun t => mem_union.mpr (Or.inl t)) (fun t => mem_union.mpr (Or.inl t))

end ShortStack

end KKMS

namespace KKMS.ShortStack

open SimpleGraph Finset DenseLift

variable {N k s : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V A : Finset (Fin N))

def partners (k : ℕ) (x y : Fin N) : Finset (Fin N) :=
  (nbrsIn G V x).filter (fun z => y ≠ z ∧ ¬ G.Adj y z ∧
    z ∉ A ∧ degIn G V z = k - 1 ∧ nbrsIn G A z = {x})

def pop (k : ℕ) (y : Fin N) : Option (Fin N × Fin N) :=
  let x := pick (nbrsIn G A y) y
  if y ∈ V ∧ y ∉ A ∧ degIn G V y = k - 1 ∧ nbrsIn G A y = {x} ∧ degIn G V x = k then
    let P := partners G V A k x y
    if h : P.Nonempty then some (x, P.min' h) else none
  else none

lemma contact {x y : Fin N} (h : EndAt G V A k x y) : x ∈ A ∧ G.Adj y x :=
  (mem_nbrsIn G).mp (h.2.2.2.symm ▸ mem_singleton_self x)

lemma hit {x y z : Fin N} (h : pop G V A k y = some (x, z)) :
    x ∈ A ∧ degIn G V x = k ∧ EndAt G V A k x y ∧ EndAt G V A k x z ∧
    y ≠ z ∧ ¬ G.Adj y z ∧ (partners G V A k x y).card ≤ k := by
  unfold pop at h
  dsimp only at h
  split at h
  next ha =>
    split at h
    next hp =>
      have hm := mem_filter.mp (min'_mem _ hp)
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hy, hyA, hdy, hr, hdx⟩ := ha
      obtain ⟨hn, hne, hna, hzA, hdz, hrz⟩ := hm
      have hx := ((mem_nbrsIn G).mp (hr.symm ▸ mem_singleton_self _)).1
      exact ⟨hx, hdx, ⟨hy, hyA, hdy, hr⟩,
        ⟨((mem_nbrsIn G).mp hn).1, hzA, hdz, hrz⟩, hne, hna,
        (card_filter_le _ _).trans hdx.le⟩
    next => cases h
  next => cases h

lemma complete {y z : Fin N} (hl : Live G V A k y z) : pop G V A k y ≠ none := by
  obtain ⟨hne, hna, x, hd, hy, hz⟩ := hl
  have hr : pick (nbrsIn G A y) y = x := by
    have hs : (nbrsIn G A y).Nonempty := ⟨x, (mem_nbrsIn G).mpr (contact G V A hy)⟩
    exact mem_singleton.mp (Finset.mem_of_subset hy.2.2.2.subset (picked hs y))
  have hp : (partners G V A k x y).Nonempty :=
    ⟨z, mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hz.1, (contact G V A hz).2.symm⟩,
      hne, hna, hz.2⟩⟩
  have hc : y ∈ V ∧ y ∉ A ∧ degIn G V y = k - 1 ∧ nbrsIn G A y = {x} ∧
      degIn G V x = k := ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, hd⟩
  intro h
  simp only [pop, hr, ite_eq_left hc, dite_eq_left hp] at h
  cases h

lemma reverse {y z : Fin N} (h : Live G V A k y z) : Live G V A k z y := by
  obtain ⟨hne, hn, x, hd, hy, hz⟩ := h
  exact ⟨hne.symm, fun e => hn e.symm, x, hd, hz, hy⟩

/-- The tail has no stale copies of the popped vertex. -/
theorem failed_pop {S : Finset (Fin N)} {y : Fin N} (h : Covers G V A k S)
    (hf : pop G V A k y = none) : Covers G V A k (S.erase y) := by
  apply miss G h
  intro u v hl
  constructor
  · intro e
    subst u
    exact complete G V A hl hf
  · intro e
    subst v
    exact complete G V A (reverse G V A hl) hf

def inspect (k : ℕ) :
    List (Fin N) → Option (Fin N × Fin N × Fin N) × List (Fin N) × ℕ
  | [] => (none, [], 0)
  | y :: ys =>
    match pop G V A k y with
    | some (x,z) => (some (x,y,z), ys, 1)
    | none =>
      let rest := inspect k ys
      (rest.1, rest.2.1, rest.2.2 + 1)

theorem inspect_spec (q : List (Fin N)) (h : Covers G V A k q.toFinset) :
    let res := inspect G V A k q
    res.2.1.length + res.2.2 = q.length ∧
    (res.1 = none ↔ (findShortRule3 G V A k).1 = none) ∧
    ∀ x y z, res.1 = some (x,y,z) →
      pop G V A k y = some (x,z) ∧ Covers G V A k (insert y res.2.1.toFinset) := by
  have hold := findShortRule3_spec G (V := V) (A := A) (k := k)
  induction q with
  | nil =>
    refine ⟨rfl, iff_of_true rfl ?_, fun _ _ _ e => by cases e⟩
    cases he : (findShortRule3 G V A k).1 with
    | none => rfl
    | some t =>
      obtain ⟨x,y,z⟩ := t
      obtain ⟨_, hd, hy, hz, hne, hna, hdy, hdz, hny, hnz⟩ := hold.2.1 x y z he
      have hc := h y z ⟨hne, hna, x, hd, ⟨(mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2, hdy, hny⟩,
        ⟨(mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2, hdz, hnz⟩⟩
      simp at hc
  | cons y ys ih =>
    rw [inspect]
    cases he : pop G V A k y with
    | none =>
      have hc := failed_pop G V A h he
      have hs : Covers G V A k ys.toFinset := by
        intro u v hl
        have keep (a : Fin N) (ha : a ∈ (y :: ys).toFinset.erase y) : a ∈ ys.toFinset :=
          List.mem_toFinset.mpr ((List.mem_cons.mp
            (List.mem_toFinset.mp (mem_of_mem_erase ha))).resolve_left (mem_erase.mp ha).1)
        exact (hc u v hl).imp (keep u) (keep v)
      have hrec := ih hs
      refine ⟨?_, hrec.2⟩
      change (inspect G V A k ys).2.1.length + ((inspect G V A k ys).2.2 + 1) = _
      rw [← Nat.add_assoc, hrec.1, List.length_cons]
    | some t =>
      obtain ⟨x,z⟩ := t
      have ⟨hx, hd, hy, hz, hne, hna, _⟩ := hit G V A he
      have ho : (findShortRule3 G V A k).1 ≠ none := fun hn =>
        hna (hold.2.2 hn x hx hd y (mem_sdiff.mpr ⟨hy.1, hy.2.1⟩)
          z (mem_sdiff.mpr ⟨hz.1, hz.2.1⟩) hne hy.2.2.1 hz.2.2.1 hy.2.2.2 hz.2.2.2)
      refine ⟨rfl, iff_of_false (fun e => by cases e) ho, ?_⟩
      intro a b c heq
      change some (x,y,z) = some (a,b,c) at heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨e1,e2,e3⟩ := heq
      subst a; subst b; subst c
      have hset : insert y ys.toFinset = (y :: ys).toFinset := by ext w; simp
      exact ⟨he, hset.symm ▸ h⟩

lemma push_bound {B : Finset (Fin N)} (hk : 1 ≤ k) (ho : HasStrictOreOn G V k)
    (ha : A ⊆ V) (hb : B ⊆ V) :
    (touched G V A B).card ≤ 2 * k * ((A \ B) ∪ (B \ A)).card := by
  let D := (A \ B) ∪ (B \ A)
  have hs : D ⊆ V := union_subset (Subset.trans sdiff_subset ha) (Subset.trans sdiff_subset hb)
  have hd (x : Fin N) (hx : x ∈ D) : degIn G V x + 1 ≤ 2 * k := by
    by_cases h0 : degIn G V x = 0
    · omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    rw [mem_nbrsIn] at hy
    have he := ho x (hs hx) y hy.1 hy.2
    omega
  calc (touched G V A B).card ≤ ∑ x ∈ D, (degIn G V x + 1) :=
         card_closedNbrsIn_le_sum G hs
       _ ≤ ∑ _x ∈ D, 2 * k := sum_le_sum hd
       _ = _ := by simp [Nat.mul_comm, D]

theorem exchange {q : List (Fin N)} {x y z : Fin N}
    (hk : 2 ≤ k) (hV : V.card = k * s) (ha : A ⊆ V) (hsize : A.card < s)
    (hi : IsIndep G A) (hq : Covers G V A k q.toFinset)
    (h : (inspect G V A k q).1 = some (x,y,z)) :
    let B := insert y (insert z (A.erase x))
    B ⊆ V ∧ B.card = A.card + 1 ∧ IsIndep G B ∧ cutPhi G V B s = cutPhi G V A s ∧
      Covers G V B k ((inspect G V A k q).2.1.toFinset ∪ touched G V A B) := by
  obtain ⟨hp, ht⟩ := (inspect_spec G V A q hq).2.2 x y z h
  obtain ⟨hx, hd, hy, hz, hne, hna, _⟩ := hit G V A hp
  obtain ⟨hs, hc, hI, hphi⟩ := short_rule3_gain G hk hV ha hsize hi hx hd
    (mem_sdiff.mpr ⟨hy.1, hy.2.1⟩) (mem_sdiff.mpr ⟨hz.1, hz.2.1⟩) hne hna
    hy.2.2.1 hz.2.2.1 hy.2.2.2 hz.2.2.2
  let B := insert y (insert z (A.erase x))
  have hyt : y ∈ touched G V A B := mem_filter.mpr ⟨hy.1,
    Or.inl (mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_insert_self _ _, hy.2.1⟩)))⟩
  have hu := refresh G ht B
  refine ⟨hs, hc, hI, hphi, ?_⟩
  intro u w hl
  have keep (a : Fin N) (hm : a ∈ insert y (inspect G V A k q).2.1.toFinset ∪ touched G V A B) :
      a ∈ (inspect G V A k q).2.1.toFinset ∪ touched G V A B := by
    rcases mem_union.mp hm with hmem | ht'
    · rcases mem_insert.mp hmem with e | hm'
      · exact mem_union_right _ (e.symm ▸ hyt)
      · exact mem_union_left _ hm'
    · exact mem_union_right _ ht'
  exact (hu u w hl).imp (keep u) (keep w)

end KKMS.ShortStack
