module

public import KKMS.AccessTree

@[expose] public section

/-! Section 9, the alternating search on the fixed double-to-target
contact graph. The state saved at an exposed double is a matching
leaving that very double free. A failed search returns a tight cut. -/

namespace KKMS.ExposureQueue

open SimpleGraph Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D X : Finset (Fin n))

abbrev Map (n : ℕ) := Fin n → Fin n
abbrev Saved (n : ℕ) := Fin n → Map n

structure Matching (n : ℕ) where
  used : Finset (Fin n)
  mate : Map n

structure Legal (M : Matching n) : Prop where
  sub : M.used ⊆ X
  hits : ∀ x ∈ M.used, M.mate x ∈ D ∧ G.Adj (M.mate x) x
  inj : Set.InjOn M.mate (↑M.used : Set (Fin n))

/-- Unmatched doubles together with the original mates of the reached positions. -/
def exposed (D : Finset (Fin n)) (M : Matching n) (T : Finset (Fin n)) :=
  D \ (M.used \ T).image M.mate

def boundary (U : Finset (Fin n)) :=
  X.filter fun x => (nbrsIn G U x).Nonempty

structure Inv (M : Matching n) (T : Finset (Fin n)) (a : Saved n) : Prop where
  base : Legal G D X M
  seen : T ⊆ M.used
  valid : ∀ u ∈ exposed D M T, Legal G D X ⟨M.used, a u⟩
  free : ∀ u ∈ exposed D M T, ∀ x ∈ M.used, a u x ≠ u
  same : ∀ u ∈ exposed D M T, ∀ x ∈ M.used \ T, a u x = M.mate x

variable {D X} {M : Matching n} {T : Finset (Fin n)} {a : Saved n}

omit [DecidableRel G.Adj] in
lemma seed (h : Legal G D X M) : Inv G D X M ∅ (fun _ => M.mate) := by
  refine ⟨h, empty_subset _, fun _ _ => h, ?_, fun _ _ _ _ => rfl⟩
  intro u hu x hx he
  exact (mem_sdiff.mp hu).2 (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,notMem_empty _⟩,he⟩)

omit [DecidableRel G.Adj] in
lemma patch (h : Inv G D X M T a) {x u} (hx : x ∈ X) (hu : u ∈ exposed D M T)
    (he : G.Adj u x) :
    Legal G D X ⟨insert x M.used, Function.update (a u) x u⟩ := by
  have hv := h.valid u hu
  refine ⟨insert_subset hx h.base.sub, ?_, ?_⟩
  · intro y hy
    by_cases hyx : y = x
    · subst y
      change Function.update (a u) x u x ∈ D ∧ G.Adj (Function.update (a u) x u x) x
      rw [Function.update_self]
      exact ⟨(mem_sdiff.mp hu).1,he⟩
    · change Function.update (a u) x u y ∈ D ∧ G.Adj (Function.update (a u) x u y) y
      rw [Function.update_of_ne hyx]
      exact hv.hits y ((mem_insert.mp hy).resolve_left hyx)
  · intro y hy z hz e
    change Function.update (a u) x u y = Function.update (a u) x u z at e
    by_cases hyx : y = x
    · subst y
      by_contra hxz
      rw [Function.update_self, Function.update_of_ne (Ne.symm hxz)] at e
      exact h.free u hu z ((mem_insert.mp hz).resolve_left (Ne.symm hxz)) e.symm
    have hy' := (mem_insert.mp hy).resolve_left hyx
    rw [Function.update_of_ne hyx] at e
    by_cases hzx : z = x
    · subst z
      rw [Function.update_self] at e
      exact (h.free u hu y hy' e).elim
    rw [Function.update_of_ne hzx] at e
    exact hv.inj hy' ((mem_insert.mp hz).resolve_left hzx) e

def record (M : Matching n) (a : Saved n) (x u : Fin n) : Saved n :=
  Function.update a (M.mate x) (Function.update (a u) x u)

omit [DecidableRel G.Adj] in
lemma step (h : Inv G D X M T a) {x u} (hx : x ∈ M.used) (hn : x ∉ T)
    (hu : u ∈ exposed D M T) (he : G.Adj u x) :
    Inv G D X M (insert x T) (record M a x u) := by
  have hs : a u x = M.mate x := h.same u hu x (mem_sdiff.mpr ⟨hx,hn⟩)
  have hm : M.mate x ≠ u := by rw [← hs]; exact h.free u hu x hx
  have hprev (v) (hv : v ∈ exposed D M (insert x T)) (hne : v ≠ M.mate x) :
      v ∈ exposed D M T := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, ?_⟩
    intro e
    obtain ⟨y,hy,hvy⟩ := mem_image.mp e
    have hyx : y ≠ x := by intro heq; subst y; exact hne hvy.symm
    have hny : y ∉ insert x T := fun hy' =>
      (mem_sdiff.mp hy).2 ((mem_insert.mp hy').resolve_left hyx)
    exact (mem_sdiff.mp hv).2
      (mem_image.mpr ⟨y,mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,hny⟩,hvy⟩)
  refine ⟨h.base,insert_subset hx h.seen,?_,?_,?_⟩
  · intro v hv
    unfold record
    by_cases hne : v = M.mate x
    · subst v
      rw [Function.update_self]
      have hp := patch G h (h.base.sub hx) hu he
      rw [insert_eq_of_mem hx] at hp
      exact hp
    rw [Function.update_of_ne hne]
    exact h.valid v (hprev _ hv hne)
  · intro v hv y hy
    unfold record
    by_cases hne : v = M.mate x
    · subst v
      rw [Function.update_self]
      by_cases hyx : y = x
      · subst y; rw [Function.update_self]; exact hm.symm
      rw [Function.update_of_ne hyx, ← hs]
      exact fun e => hyx ((h.valid u hu).inj hy hx e)
    rw [Function.update_of_ne hne]
    exact h.free v (hprev _ hv hne) y hy
  · intro v hv y hy
    have hyx : y ≠ x := fun e => (mem_sdiff.mp hy).2 (mem_insert.mpr (Or.inl e))
    have hy' : y ∈ M.used \ T := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun e =>
      (mem_sdiff.mp hy).2 (mem_insert_of_mem e)⟩
    unfold record
    by_cases hne : v = M.mate x
    · subst v
      rw [Function.update_self, Function.update_of_ne hyx]
      exact h.same u hu y hy'
    rw [Function.update_of_ne hne]
    exact h.same v (hprev _ hv hne) y hy'

def empty (n : ℕ) : Matching n := ⟨∅,id⟩

def search (D X : Finset (Fin n)) (M : Matching n) :
    ℕ → Finset (Fin n) → Saved n → Option (Matching n) × Finset (Fin n) × ℕ
  | 0, T, _ => (none,T,0)
  | fuel+1, T, a =>
    let U := exposed D M T
    let C := boundary G X U \ T
    if hc : C.Nonempty then
      let x := C.min' hc
      let R := nbrsIn G U x
      if hr : R.Nonempty then
        let u := R.min' hr
        if x ∈ M.used then
          let out := search D X M fuel (insert x T) (record M a x u)
          (out.1,out.2.1,out.2.2 + 1)
        else (some ⟨insert x M.used, Function.update (a u) x u⟩,T,1)
      else (none,T,1)
    else (none,T,1)

def Cut (D X : Finset (Fin n)) (M : Matching n) (T : Finset (Fin n)) : Prop :=
  T ⊆ M.used ∧ boundary G X (exposed D M T) ⊆ T ∧
    (exposed D M T).card + M.used.card = D.card + T.card

lemma exhausted (h : Inv G D X M T a)
    (hc : ¬ (boundary G X (exposed D M T) \ T).Nonempty) :
    Cut G D X M T := by
  have hi : Set.InjOn M.mate (↑(M.used \ T) : Set (Fin n)) := by
    intro x hx y hy he
    exact h.base.inj (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 he
  have hs : (M.used \ T).image M.mate ⊆ D := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact (h.base.hits x (mem_sdiff.mp hx).1).1
  refine ⟨h.seen, fun x hx => by
    by_contra hn
    exact hc ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩, ?_⟩
  have ha := card_le_card hs
  rw [card_image_iff.mpr hi,card_sdiff_of_subset h.seen] at ha
  have hb := card_le_card h.seen
  rw [exposed,card_sdiff_of_subset hs,card_image_iff.mpr hi,card_sdiff_of_subset h.seen]
  omega

theorem search_spec (D X : Finset (Fin n)) (M : Matching n) :
    ∀ (fuel : ℕ) (T : Finset (Fin n)) (a : Saved n),
      Inv G D X M T a → M.used.card < fuel + T.card →
      let out := search G D X M fuel T a
      (∀ M', out.1 = some M' → Legal G D X M' ∧ M'.used.card = M.used.card + 1) ∧
      (out.1 = none → Cut G D X M out.2.1) ∧ out.2.2 + T.card ≤ M.used.card + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro T a h hf
    have := card_le_card h.seen
    omega
  | succ fuel ih =>
    intro T a h hf
    rw [search]
    dsimp only
    split
    next hc =>
      let x := (boundary G X (exposed D M T) \ T).min' hc
      have hx : x ∈ boundary G X (exposed D M T) \ T := min'_mem _ hc
      obtain ⟨hxc,hn⟩ := mem_sdiff.mp hx
      obtain ⟨hxX,hr⟩ := mem_filter.mp hxc
      rw [dite_eq_left hr]
      let u := (nbrsIn G (exposed D M T) x).min' hr
      have hu : u ∈ nbrsIn G (exposed D M T) x := min'_mem _ hr
      obtain ⟨huU,he⟩ := (mem_nbrsIn G).mp hu
      by_cases hm : x ∈ M.used
      · rw [ite_eq_left hm]
        have hrec := ih (insert x T) _ (step G h hm hn huU he.symm)
          (by rw [card_insert_of_notMem hn]; omega)
        have hb := hrec.2.2
        rw [card_insert_of_notMem hn] at hb
        exact ⟨hrec.1,hrec.2.1,by
          rw [Nat.add_comm T.card 1, ← Nat.add_assoc] at hb
          exact hb⟩
      rw [ite_eq_right hm]
      refine ⟨?_,(fun h' => by cases h'),by
        change 1 + T.card ≤ M.used.card + 1
        rw [Nat.add_comm]
        exact Nat.add_le_add_right (card_le_card h.seen) 1⟩
      intro M' e
      cases e
      exact ⟨patch G h hxX huU he.symm,card_insert_of_notMem hm⟩
    next hc =>
      exact ⟨(fun _ e => by cases e),(fun _ => exhausted G h hc),
        by
          change 1 + T.card ≤ M.used.card + 1
          rw [Nat.add_comm]
          exact Nat.add_le_add_right (card_le_card h.seen) 1⟩

lemma maximum (h : Cut G D X M T) {P : Matching n} (hp : Legal G D X P) :
    P.used.card ≤ M.used.card := by
  let U := exposed D M T
  have hi : Set.InjOn P.mate (↑(P.used \ T) : Set (Fin n)) := by
    intro x hx y hy he
    exact hp.inj (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 he
  have hs : (P.used \ T).image P.mate ⊆ D \ U := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hd,he⟩ := hp.hits x hm
    exact mem_sdiff.mpr ⟨hd,fun hu => hn (h.2.1 (mem_filter.mpr ⟨hp.sub hm,
      ⟨P.mate x,(mem_nbrsIn G).mpr ⟨hu,he.symm⟩⟩⟩))⟩
  have ht := card_le_card hs
  have hu : U ⊆ D := sdiff_subset
  rw [card_image_iff.mpr hi,card_sdiff_of_subset hu] at ht
  have hc : U.card + M.used.card = D.card + T.card := h.2.2
  have hu' := card_le_card hu
  have hv : P.used.card ≤ (P.used \ T).card + T.card := by
    have hsub : P.used ⊆ (P.used \ T) ∪ T := by
      intro x hx
      by_cases hm : x ∈ T
      · exact mem_union_right _ hm
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  omega

def loop (D X : Finset (Fin n)) : ℕ → Matching n → Matching n × Finset (Fin n) × ℕ
  | 0, M => (M,∅,0)
  | fuel+1, M =>
    let out := search G D X M (M.used.card + 1) ∅ (fun _ => M.mate)
    match out.1 with
    | some P =>
      let nextRun := loop D X fuel P
      (nextRun.1,nextRun.2.1,nextRun.2.2 + out.2.2)
    | none => (M,out.2.1,out.2.2)

theorem loop_spec (D X : Finset (Fin n)) :
    ∀ (fuel : ℕ) (M : Matching n), Legal G D X M → X.card < fuel + M.used.card →
      let out := loop G D X fuel M
      Legal G D X out.1 ∧ Cut G D X out.1 out.2.1 ∧ out.2.2 ≤ fuel * (X.card + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro M h hf
    have := card_le_card h.sub
    omega
  | succ fuel ih =>
    intro M h hf
    have hs := search_spec G D X M (M.used.card + 1) ∅ _ (seed G h) (by omega)
    have hb : (search G D X M (M.used.card + 1) ∅ (fun _ => M.mate)).2.2 ≤ X.card + 1 := by
      have hm := card_le_card h.sub
      have ht := hs.2.2
      rw [card_empty, Nat.add_zero] at ht
      omega
    rw [loop, Nat.succ_mul fuel (X.card + 1)]
    dsimp only
    cases he : (search G D X M (M.used.card + 1) ∅ (fun _ => M.mate)).1 with
    | none => exact ⟨h,hs.2.1 he,hb.trans (Nat.le_add_left _ _)⟩
    | some P =>
      obtain ⟨hp,hc⟩ := hs.1 P he
      have hi := ih P hp (by omega)
      exact ⟨hi.1,hi.2.1,Nat.add_le_add hi.2.2 hb⟩

def solve (D X : Finset (Fin n)) := loop G D X (X.card + 1) (empty n)

theorem solve_spec (D X : Finset (Fin n)) :
    let out := solve G D X
    let U := exposed D out.1 out.2.1
    Legal G D X out.1 ∧ Cut G D X out.1 out.2.1 ∧
      (∀ P, Legal G D X P → P.used.card ≤ out.1.used.card) ∧
      (boundary G X U).card + (D.card - out.1.used.card) ≤ U.card ∧
      out.2.2 ≤ (X.card + 1)^2 := by
  have h0 : Legal G D X (empty n) :=
    ⟨empty_subset _,fun _ h => (notMem_empty _ h).elim,fun {_} h => (notMem_empty _ h).elim⟩
  have h := loop_spec G D X (X.card+1) _ h0 (by omega)
  refine ⟨h.1,h.2.1,fun P hp => maximum G h.2.1 hp,?_,by rw [sq]; exact h.2.2⟩
  let out := solve G D X
  have hs : out.1.used.image out.1.mate ⊆ D := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (h.1.hits x hx).1
  have hm := card_le_card hs
  rw [card_image_iff.mpr (show Set.InjOn out.1.mate (↑out.1.used : Set (Fin n)) from h.1.inj)] at hm
  have hcut : Cut G D X out.1 out.2.1 := h.2.1
  have ht' := card_le_card hcut.2.1
  have hc' := hcut.2.2
  change (boundary G X (exposed D out.1 out.2.1)).card + (D.card - out.1.used.card) ≤
    (exposed D out.1 out.2.1).card
  omega

/-- Initialize the matching on the leaf selected by the computed access tree. -/
def doubles {r : ℕ} (V : Finset (Fin n)) (f : Fin n → Fin r) (S L : Fin r) :=
  let X := colorClassOn V f (AccessTree.terminal G V f S).2.1
  let D := (colorClassOn V f L).filter fun u => degIn G X u = 2
  solve G D X

theorem doubles_spec {r : ℕ} (V : Finset (Fin n)) (f : Fin n → Fin r) (S L : Fin r) :
    let X := colorClassOn V f (AccessTree.terminal G V f S).2.1
    let D := (colorClassOn V f L).filter fun u => degIn G X u = 2
    let out := doubles G V f S L
    Legal G D X out.1 ∧ (∀ P, Legal G D X P → P.used.card ≤ out.1.used.card) ∧
      (boundary G X (exposed D out.1 out.2.1)).card + (D.card - out.1.used.card) ≤
        (exposed D out.1 out.2.1).card ∧ out.2.2 ≤ (X.card + 1)^2 := by
  intro X D out
  have h := solve_spec G D X
  exact ⟨h.1,h.2.2⟩

end KKMS.ExposureQueue
