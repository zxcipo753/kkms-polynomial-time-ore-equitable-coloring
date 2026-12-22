module

public import KKMS.SoloFive

@[expose] public section

/-! Some departures can finish without a cleaning exchange. At four
colors replace the common recipient by both solos. At five colors
send a marked full-class member to the vacancy and replace it by
a solo payer. Only one three-color computation is used per attempt. -/

namespace KKMS.DirectDeparture

open Finset SimpleGraph BicliqueTransfer

variable {n m r s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  {V T : Finset (Fin n)}

def extend (T : Finset (Fin n)) (f : Fin n → Fin m) (v : Fin n) : Fin (m+1) :=
  if v ∈ T then 0 else (f v).succ

omit [DecidableRel G.Adj] in
theorem extend_spec (hm : 1 ≤ m) (ht : T ⊆ V) (hc : T.card = s) (hi : IsIndep G T)
    (hw : (V \ T).card = m * s) {f : Fin n → Fin m} (hf : IsEqualOn G (V \ T) m f) :
    IsEqualOn G V (m+1) (extend T f) := by
  have hsize (i : Fin (m+1)) : (colorClassOn V (extend T f) i).card = s := by
    refine Fin.cases ?_ (fun j => ?_) i
    · have hzero : colorClassOn V (extend T f) 0 = T := by
        ext x
        rw [colorClassOn,mem_filter,extend]
        by_cases hx : x ∈ T
        · exact iff_of_true ⟨ht hx,ite_eq_left hx⟩ hx
        rw [ite_eq_right hx]
        exact iff_of_false (fun e => Fin.succ_ne_zero _ e.2) hx
      rw [hzero,hc]
    · have hsucc : colorClassOn V (extend T f) j.succ = colorClassOn (V \ T) f j := by
        ext x
        rw [colorClassOn, colorClassOn, mem_filter, mem_filter, mem_sdiff, extend]
        by_cases hx : x ∈ T
        · rw [ite_eq_left hx]
          exact iff_of_false (fun e => Fin.succ_ne_zero _ e.2.symm) (fun e => e.1.2 hx)
        rw [ite_eq_right hx]
        exact ⟨fun e => ⟨⟨e.1,hx⟩,Fin.succ_injective _ e.2⟩,
          fun e => ⟨e.1.1,congrArg Fin.succ e.2⟩⟩
      rw [hsucc]
      exact equalOn_class_card hm hw hf j
  refine ⟨?_,fun i j => (hsize i).trans (hsize j).symm⟩
  intro u hu v hv he
  unfold extend
  by_cases h : u ∈ T
  · rw [ite_eq_left h]
    have hn : v ∉ T := fun e => hi u h v e he
    rw [ite_eq_right hn]
    exact (Fin.succ_ne_zero _).symm
  rw [ite_eq_right h]
  by_cases h' : v ∈ T
  · rw [ite_eq_left h']
    exact Fin.succ_ne_zero _
  rw [ite_eq_right h']
  exact fun e => hf.1 u (mem_sdiff.mpr ⟨hu,h⟩) v (mem_sdiff.mpr ⟨hv,h'⟩) he
    (Fin.succ_injective _ e)

def attach (V T : Finset (Fin n)) (s : ℕ) (child : Unit → Option (Fin n → Fin m)) :
    Option (Fin n → Fin (m+1)) :=
  if T ⊆ V ∧ T.card = s ∧ (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧ (V \ T).card = m*s then
    (child ()).map (extend T)
  else none

lemma attach_spec (hm : 1 ≤ m) (child : Unit → Option (Fin n → Fin m))
    (hchild : ∀ f, child () = some f → IsEqualOn G (V \ T) m f)
    {g} (he : attach G V T s child = some g) :
    IsEqualOn G V (m+1) g := by
  unfold attach at he
  split at he
  next h =>
    cases hh : child () with
    | none => rw [hh] at he; cases he
    | some f =>
      rw [hh, Option.map_some] at he
      cases he
      exact extend_spec G hm h.1 h.2.1 h.2.2.1 h.2.2.2 (hchild f hh)
  next => cases he

def three (W : Finset (Fin n)) : Option (Fin n → Fin 3) :=
  if W.card % 3 = 0 ∧ ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → degIn G W x + degIn G W y ≤ 6 then
    (solveDisconnectedThree G W).1
  else none

lemma three_spec (W : Finset (Fin n)) (f : Fin n → Fin 3) (h : three G W = some f) :
    IsEqualOn G W 3 f := by
  unfold three at h
  split at h
  next hh =>
    exact isEqualOn_of_isEquitableOn_dvd (by decide) hh.1
      ((solveDisconnectedThree_spec G (V := W) hh.2).2.1 _ h)
  next => cases h

def fourFrom (V T : Finset (Fin n)) (s : ℕ) :=
  attach G V T s (fun _ => three G (V \ T))

theorem fourFrom_spec {f} (h : fourFrom G V T s = some f) : IsEqualOn G V 4 f :=
  attach_spec G (V := V) (T := T) (s := s) (by decide : 1 ≤ 3)
    (fun _ => three G (V \ T)) (three_spec G (V \ T)) h

def fiveFrom (V T U : Finset (Fin n)) (s : ℕ) :=
  attach G V T s (fun _ => fourFrom G (V \ T) U s)

theorem fiveFrom_spec {U f} (h : fiveFrom G V T U s = some f) : IsEqualOn G V 5 f :=
  attach_spec G (V := V) (T := T) (s := s) (by decide : 1 ≤ 4)
    (fun _ => fourFrom G (V \ T) U s) (fun _ he => fourFrom_spec G he) h

theorem three_complete (W : Finset (Fin n)) (hc : W.card = 3*s)
    (ha : IsAdmissibleOn G W 3) : ∃ g, three G W = some g ∧ IsEqualOn G W 3 g := by
  have hn : ∀ C ⊆ W, ¬ IsOddShoreBicliqueOn G 3 C := by
    rintro C hs ⟨A,B,he,hd,ho,hp,hl,hm,hb⟩
    rw [he] at hs
    exact ha.2.2 A B (Subset.trans subset_union_left hs) (Subset.trans subset_union_right hs)
      hd ho hp hl hm hb
  obtain ⟨g,hg,_⟩ := solveDisconnectedThree_succeeds_of_nonDivComp G ha.1 ha.2.1 (Or.inl hn)
  have hmod : W.card % 3 = 0 := by omega
  have ht : three G W = some g := by
    unfold three
    rw [ite_eq_left (show W.card % 3 = 0 ∧ ∀ x ∈ W, ∀ y ∈ W,
      G.Adj x y → degIn G W x + degIn G W y ≤ 6 from ⟨hmod,ha.1⟩)]
    exact hg
  exact ⟨g,ht,three_spec G W g ht⟩

theorem fourFrom_complete (hc : V.card = 4*s) (ht : T ⊆ V)
    (hs : T.card = s) (hi : IsIndep G T) (ha : IsAdmissibleOn G (V \ T) 3) :
    ∃ g, fourFrom G V T s = some g ∧ IsEqualOn G V 4 g := by
  have hw : (V \ T).card = 3*s := by rw [card_sdiff_of_subset ht]; omega
  obtain ⟨g,hg,hprop⟩ := three_complete G _ hw ha
  refine ⟨extend T g,?_,extend_spec G (by decide) ht hs hi hw hprop⟩
  have h : T ⊆ V ∧ T.card = s ∧ (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧
      (V \ T).card = 3*s := ⟨ht,hs,hi,hw⟩
  unfold fourFrom attach
  rw [ite_eq_left h,hg,Option.map_some]

theorem fiveFrom_complete {U : Finset (Fin n)} (hc : V.card = 5*s) (ht : T ⊆ V)
    (hs : T.card = s) (hi : IsIndep G T) (hu : U ⊆ V \ T) (hus : U.card = s)
    (hui : IsIndep G U) (ha : IsAdmissibleOn G ((V \ T) \ U) 3) :
    ∃ g, fiveFrom G V T U s = some g ∧ IsEqualOn G V 5 g := by
  have hw : (V \ T).card = 4*s := by rw [card_sdiff_of_subset ht]; omega
  obtain ⟨g,hg,hprop⟩ := fourFrom_complete G hw hu hus hui ha
  refine ⟨extend T g,?_,extend_spec G (by decide) ht hs hi hw hprop⟩
  have h : T ⊆ V ∧ T.card = s ∧ (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧
      (V \ T).card = 4*s := ⟨ht,hs,hi,hw⟩
  unfold fiveFrom attach
  rw [ite_eq_left h,hg,Option.map_some]

def donor (V S : Finset (Fin n)) (s : ℕ) (f : Fin n → Fin r) :=
  ((V \ S).sort (· ≤ ·)).findSome? fun x =>
    let X := colorClassOn V f (f x)
    if X.card = s ∧ (∀ z ∈ S, ¬ G.Adj x z) then
      (((nbrsIn G V x).sort (· ≤ ·)).find? fun v =>
        decide (v ∉ S ∧ v ∉ X ∧ ∀ y ∈ X.erase x, ¬ G.Adj v y)).map
        fun v => (insert x S, insert v (X.erase x))
    else none

def attempt (V : Finset (Fin n)) (s : ℕ) (f : Fin n → Fin r) : Option (Fin n → Fin r) :=
  match (List.finRange r).find? (fun i => decide ((colorClassOn V f i).card + 1 = s)) with
  | none => none
  | some i =>
    let S := colorClassOn V f i
    if h4 : r = 4 then
      match SoloFive.pair G V S with
      | none => none
      | some (v,w,z) =>
        (fourFrom G V (insert v (insert w (S.erase z))) s).map fun g x => (g x).cast h4.symm
    else if h5 : r = 5 then
      match donor G V S s f with
      | none => none
      | some (T,U) => (fiveFrom G V T U s).map fun g x => (g x).cast h5.symm
    else none

theorem attempt_spec {f g : Fin n → Fin r} (h : attempt G V s f = some g) :
    IsEqualOn G V r g := by
  unfold attempt at h
  cases hi : (List.finRange r).find? (fun i => decide ((colorClassOn V f i).card + 1 = s)) with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    dsimp only at h
    set S := colorClassOn V f i
    by_cases h4 : r = 4
    · rw [dite_eq_left h4] at h
      subst r
      cases hp : SoloFive.pair G V S with
      | none => rw [hp] at h; cases h
      | some t =>
        obtain ⟨v,w,z⟩ := t
        rw [hp] at h
        dsimp only at h
        cases hh : fourFrom G V (insert v (insert w (S.erase z))) s with
        | none => rw [hh] at h; cases h
        | some p =>
          rw [hh,Option.map_some] at h
          cases h
          exact fourFrom_spec G hh
    rw [dite_eq_right h4] at h
    by_cases h5 : r = 5
    · rw [dite_eq_left h5] at h
      subst r
      cases hd : donor G V S s f with
      | none => rw [hd] at h; cases h
      | some t =>
        obtain ⟨T,U⟩ := t
        rw [hd] at h
        dsimp only at h
        cases hh : fiveFrom G V T U s with
        | none => rw [hh] at h; cases h
        | some p =>
          rw [hh,Option.map_some] at h
          cases h
          exact fiveFrom_spec G hh
    rw [dite_eq_right h5] at h
    cases h

end KKMS.DirectDeparture
