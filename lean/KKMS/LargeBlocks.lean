module

public import KKMS.ImbalanceRegular
public import KKMS.DenseLift

@[expose] public section

/-! Section 7. Group the closed incoming rows by their minimum vertex.
If a row crosses groups, just two overlapping rows and one common
recipient need inspection. If every row stays in one group, double
counting identifies the groups with the mutual blocks. -/

namespace KKMS.LargeBlocks

open SimpleGraph Finset Imbalance ImbalanceRegular DenseLift

variable {n r s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (V : Finset (Fin n)) (f : Fin n → Fin r)

abbrev Answer (n r : ℕ) := Option (Fin n → Fin r) × Option (Finset (Fin n))

def Solved (a : Answer n r) : Prop :=
  (∀ g, a.1 = some g → IsNearOn G V r g) ∧
  (a.1 = none → (∀ v ∈ V, degIn G V v ≤ r) ∧
    ∃ Q, a.2 = some Q ∧ Q ⊆ V ∧ Q.card = r ∧ IsCliqueIn G Q)

structure Regular : Prop where
  reg : ∀ v ∈ V, degIn G V v = r
  arcs : ∀ v ∈ V, (outNbrsDf G V f v).card = r - 2 ∧ (inNbrsDf G V f v).card = r - 2
  dup : ∀ v ∈ V, ∃ a b, a ≠ b ∧ a ∈ nbrsIn G V v ∧ b ∈ nbrsIn G V v ∧
    f a = f b ∧ nbrsIn G V v \ outNbrsDf G V f v = {a, b} ∧
    ∀ w ∈ outNbrsDf G V f v, f w ≠ f a

def probe (v : Fin n) (k : Unit → Answer n r) : Answer n r :=
  match atCenter G V f v with
  | some g => (some g, none)
  | none => k ()

def front (k : Unit → Answer n r) : Answer n r :=
  match tryLocalMoveA G V r f with
  | some g => (some g, none)
  | none =>
    let high := V.filter fun v => r < degIn G V v
    if h : high.Nonempty then probe G V f (high.min' h) (fun _ => (none, none)) else
    let full := V.filter fun v => r - 2 < (inNbrsDf G V f v).card
    if h : full.Nonempty then
      let v := full.min' h
      probe G V f v (fun _ => (none, some (cliqueOf G V f v)))
    else k ()

variable {V f}

lemma row_sub {v : Fin n} (hv : v ∈ V) : cliqueOf G V f v ⊆ V :=
  insert_subset hv fun _ h => ((mem_nbrsIn G).mp (mem_filter.mp h).1).1

lemma row_card (v : Fin n) :
    (cliqueOf G V f v).card = (inNbrsDf G V f v).card + 1 :=
  card_insert_of_notMem fun h => G.loopless.irrefl v
    ((mem_nbrsIn G).mp (mem_filter.mp h).1).2

lemma size (hr : 6 ≤ r) (h : Regular G V f) {v} (hv : v ∈ V) :
    (cliqueOf G V f v).card = r - 1 := by
  rw [row_card, (h.arcs v hv).2]
  omega

lemma hit {g : Fin n → Fin r} (hg : IsNearOn G V r g) :
    Solved G V (some g, none) := by
  refine ⟨fun c h => ?_, fun e => by cases e⟩
  exact Option.some.inj h ▸ hg

lemma found (hd : ∀ v ∈ V, degIn G V v ≤ r) {Q} (hs : Q ⊆ V)
    (hc : Q.card = r) (hq : IsCliqueIn G Q) : Solved G V ((none, some Q) : Answer n r) :=
  ⟨(fun _ h => by cases h), fun _ => ⟨hd, Q, rfl, hs, hc, hq⟩⟩

lemma probe_spec (hr : 6 ≤ r) (hc : V.card = r * s)
    (ho : HasOreOn G V (2 * r)) (he : IsEqualOn G V r f)
    (ha : tryLocalMoveA G V r f = none) {v} (hv : v ∈ V) {k : Unit → Answer n r}
    (hk : degIn G V v ≤ r → IsCliqueIn G (cliqueOf G V f v) → Solved G V (k ())) :
    Solved G V (probe G V f v k) := by
  unfold probe
  cases hb : atCenter G V f v with
  | some g => exact hit G (atCenter_sound G (by omega) hc he hv hb)
  | none =>
    obtain ⟨hd, hh⟩ := center_none G (by omega) ho he.1 ha hv hb
    apply hk hd
    intro u hu w hw huw
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hw with rfl | hw'
    · exact absurd rfl huw
    · exact ((mem_nbrsIn G).mp (mem_filter.mp hw').1).2
    · exact ((mem_nbrsIn G).mp (mem_filter.mp hu').1).2.symm
    · exact hh u hu' w hw' huw

theorem front_spec (hr : 6 ≤ r) (hc : V.card = r * s)
    (ho : HasOreOn G V (2 * r)) (he : IsEqualOn G V r f)
    {k : Unit → Answer n r}
    (hk : tryLocalMoveA G V r f = none → Regular G V f → Solved G V (k ())) :
    Solved G V (front G V f k) := by
  unfold front
  cases ha : tryLocalMoveA G V r f with
  | some g => exact hit G (tryLocalMoveA_sound G (by omega) hc he ha)
  | none =>
    dsimp only
    split
    next hh =>
      obtain ⟨hv, hvd⟩ := mem_filter.mp (min'_mem _ hh)
      exact probe_spec G hr hc ho he ha hv fun hd _ => (Nat.not_lt.mpr hd hvd).elim
    next hh =>
      have hd (v) (hv : v ∈ V) : degIn G V v ≤ r :=
        le_of_not_gt fun h => hh ⟨v, mem_filter.mpr ⟨hv, h⟩⟩
      split
      next hf =>
        obtain ⟨hv, hi⟩ := mem_filter.mp (min'_mem _ hf)
        apply probe_spec G hr hc ho he ha hv
        intro _ hq
        have hs := row_sub G (f := f) hv
        apply found G hd hs _ hq
        have hin : Set.InjOn f (↑(cliqueOf G V f ((V.filter fun v => r - 2 < (inNbrsDf G V f v).card).min' hf)) : Set (Fin n)) := by
          intro x hx y hy hxy
          by_contra h
          exact he.1 x (hs hx) y (hs hy) (hq x hx y hy h) hxy
        have hle := (card_image_iff.mpr hin).ge.trans (card_le_univ _)
        rw [Fintype.card_fin, row_card] at hle
        rw [row_card]
        omega
      next hf =>
        obtain ⟨hall, hmin⟩ := missing_none G ha
        have hlow (v) (hv : v ∈ V) : (inNbrsDf G V f v).card ≤ r - 2 :=
          le_of_not_gt fun h => hf ⟨v, mem_filter.mpr ⟨hv, h⟩⟩
        obtain ⟨hd', hu, hp⟩ := regular_counts G (by omega) he.1 hall hmin hd hlow
        exact hk ha ⟨hd', hu, hp⟩

def tag (V : Finset (Fin n)) (f : Fin n → Fin r) (v : Fin n) : Fin n :=
  (cliqueOf G V f v).min' ⟨v, mem_insert_self v _⟩

def cross (V : Finset (Fin n)) (f : Fin n → Fin r) (v : Fin n) :=
  (cliqueOf G V f v).filter fun u => tag G V f u ≠ tag G V f v

def Closed (V : Finset (Fin n)) (f : Fin n → Fin r) : Prop :=
  ∀ v ∈ V, ∀ u ∈ cliqueOf G V f v, cliqueOf G V f u = cliqueOf G V f v

/-- The row of v is contained in the closed outgoing row of its tag.
Both rows have the same cardinality. -/
theorem blocks (hr : 6 ≤ r) (h : Regular G V f) (hm : ∀ v ∈ V, ¬ (cross G V f v).Nonempty) :
    Closed G V f := by
  have ht (v) (hv : v ∈ V) (u) (hu : u ∈ cliqueOf G V f v) :
      tag G V f u = tag G V f v :=
    Classical.byContradiction fun he => hm v hv ⟨u, mem_filter.mpr ⟨hu, he⟩⟩
  have eqn (v) (hv : v ∈ V) : cliqueOf G V f v =
      insert (tag G V f v) (outNbrsDf G V f (tag G V f v)) := by
    have hm' : tag G V f v ∈ cliqueOf G V f v := min'_mem _ ⟨v, mem_insert_self _ _⟩
    have htV := row_sub G hv hm'
    apply eq_of_subset_of_card_le
    · intro u hu
      rw [← ht v hv u hu]
      have hu' : tag G V f u ∈ cliqueOf G V f u := min'_mem _ ⟨u, mem_insert_self _ _⟩
      rcases mem_insert.mp hu' with e | e
      · exact mem_insert.mpr (Or.inl e.symm)
      · have hp := (mem_filter.mp e).2
        exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hp.2.1, hp.2.2.1⟩, hp⟩)
    · refine (card_insert_le _ _).trans ?_
      rw [(h.arcs _ htV).1, size G hr h hv]
      omega
  intro v hv u hu
  rw [eqn _ (row_sub G hv hu), eqn _ hv, ht v hv u hu]

lemma closed_mutual (hb : Closed G V f) {v u} (hv : v ∈ V)
    (hu : u ∈ cliqueOf G V f v) (hne : u ≠ v) : IsMutualPair G V f u v := by
  have hv' : v ∈ cliqueOf G V f u := by rw [hb v hv u hu]; exact mem_insert_self v _
  exact ⟨(mem_filter.mp ((mem_insert.mp hu).resolve_left hne)).2,
    (mem_filter.mp ((mem_insert.mp hv').resolve_left hne.symm)).2⟩

lemma lost (he : IsProperOn G V r f) (h : Regular G V f)
    {T : Finset (Fin n)} (hs : T ⊆ V) (hc : IsCliqueIn G T)
    {x} (hx : x ∈ V) (hn : T ⊆ nbrsIn G V x) :
    (T \ outNbrsDf G V f x).card ≤ 1 := by
  obtain ⟨a, b, _, _, _, hab, hd, _⟩ := h.dup x hx
  have same (p) (hp : p ∈ T \ outNbrsDf G V f x) : f p = f b := by
    obtain ⟨hm, ho⟩ := mem_sdiff.mp hp
    have hp' : p ∈ ({a, b} : Finset (Fin n)) := hd ▸ mem_sdiff.mpr ⟨hn hm, ho⟩
    simp only [mem_insert, mem_singleton] at hp'
    rcases hp' with h' | h'
    · exact (congrArg f h').trans hab
    · exact congrArg f h'
  apply card_le_one.mpr
  intro p hp q hq
  by_contra hn'
  have hp' := (mem_sdiff.mp hp).1
  have hq' := (mem_sdiff.mp hq).1
  exact he p (hs hp') q (hs hq') (hc p hp' q hq' hn') ((same p hp).trans (same q hq).symm)

def contact (V : Finset (Fin n)) (f : Fin n → Fin r) (A B : Finset (Fin n))
    (x : Fin n) : Answer n r :=
  let missed := B.filter fun w => ¬ G.Adj x w
  if hw : missed.Nonempty then
    let w := missed.min' hw
    let both := (A ∩ B) ∩ outNbrsDf G V f x ∩ outNbrsDf G V f w
    probe G V f (pick both x) (fun _ => (none, none))
  else (none, some (insert x B))

set_option maxHeartbeats 800000 in
lemma contact_spec (hr : 6 ≤ r) (hc : V.card = r * s)
    (ho : HasOreOn G V (2 * r)) (he : IsEqualOn G V r f)
    (ha : tryLocalMoveA G V r f = none) (h : Regular G V f)
    {A B : Finset (Fin n)} (hAV : A ⊆ V) (hBV : B ⊆ V)
    (hA : IsCliqueIn G A) (hB : IsCliqueIn G B)
    (hBc : B.card = r - 1) (ht : 3 ≤ (A ∩ B).card) {x} (hx : x ∈ A \ B) :
    Solved G V (contact G V f A B x) := by
  obtain ⟨hxa, hxb⟩ := mem_sdiff.mp hx
  unfold contact
  dsimp only
  split
  next hw =>
    let w := (B.filter fun z => ¬ G.Adj x z).min' hw
    have hmw : w ∈ B ∧ ¬ G.Adj x w := mem_filter.mp (min'_mem _ hw)
    have hn : x ≠ w := fun e => hxb (e.symm ▸ hmw.1)
    have hwa : w ∉ A := fun hm => hmw.2 (hA x hxa w hm hn)
    let T := A ∩ B
    have hTV : T ⊆ V := fun _ ht' => hAV (mem_inter.mp ht').1
    have hT : IsCliqueIn G T := fun u hu v hv huv =>
      hA u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 huv
    have htx : T ⊆ nbrsIn G V x := fun z hz =>
      (mem_nbrsIn G).mpr ⟨hTV hz, hA x hxa z (mem_inter.mp hz).1
        (fun e => hxb (e.symm ▸ (mem_inter.mp hz).2))⟩
    have htw : T ⊆ nbrsIn G V w := fun z hz =>
      (mem_nbrsIn G).mpr ⟨hTV hz, hB w hmw.1 z (mem_inter.mp hz).2
        (fun e => hwa (e.symm ▸ (mem_inter.mp hz).1))⟩
    have hx1 := lost G he.1 h hTV hT (hAV hxa) htx
    have hw1 := lost G he.1 h hTV hT (hBV hmw.1) htw
    let U := T ∩ outNbrsDf G V f x
    have hw2 : (U \ outNbrsDf G V f w).card ≤ 1 :=
      (card_le_card (show U \ outNbrsDf G V f w ⊆ T \ outNbrsDf G V f w from
        fun _ hz => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).1, (mem_sdiff.mp hz).2⟩)).trans hw1
    have h1 := card_sdiff_add_card_inter T (outNbrsDf G V f x)
    have h2 := card_sdiff_add_card_inter U (outNbrsDf G V f w)
    have hne : (U ∩ outNbrsDf G V f w).Nonempty := card_pos.mp (by
      change 3 ≤ T.card at ht
      change _ + U.card = T.card at h1
      omega)
    have hp := picked hne x
    obtain ⟨hpu, hpw⟩ := mem_inter.mp hp
    obtain ⟨hpt, hpx⟩ := mem_inter.mp hpu
    apply probe_spec G hr hc ho he ha (hTV hpt)
    intro _ hcl
    have xin := (mem_filter.mp hpx).2
    have win := (mem_filter.mp hpw).2
    exact (hmw.2 (hcl x (mem_insert_of_mem (mem_filter.mpr
      ⟨(mem_nbrsIn G).mpr ⟨hAV hxa, xin.2.2.1.symm⟩, xin⟩)) w
      (mem_insert_of_mem (mem_filter.mpr
        ⟨(mem_nbrsIn G).mpr ⟨hBV hmw.1, win.2.2.1.symm⟩, win⟩)) hn)).elim
  next hw =>
    have hall (w) (hw' : w ∈ B) : G.Adj x w :=
      Classical.byContradiction fun h' => hw ⟨w, mem_filter.mpr ⟨hw', h'⟩⟩
    apply found G (fun v hv => (h.reg v hv).le) (insert_subset (hAV hxa) hBV)
      (by rw [card_insert_of_notMem hxb, hBc]; omega)
    intro u hu v hv huv
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact absurd rfl huv
    · exact hall _ hv'
    · exact (hall _ hu').symm
    · exact hB u hu' v hv' huv

def overlap (V : Finset (Fin n)) (f : Fin n → Fin r) (u v : Fin n) : Answer n r :=
  probe G V f u fun _ =>
  probe G V f v fun _ =>
    let A := cliqueOf G V f u
    let B := cliqueOf G V f v
    contact G V f A B (pick (A \ B) u)

lemma overlap_spec (hr : 6 ≤ r) (hc : V.card = r * s)
    (ho : HasOreOn G V (2 * r)) (he : IsEqualOn G V r f)
    (ha : tryLocalMoveA G V r f = none) (h : Regular G V f)
    {u v} (hv : v ∈ V) (hu : u ∈ cross G V f v) :
    Solved G V (overlap G V f u v) := by
  obtain ⟨hub, hne⟩ := mem_filter.mp hu
  have hBV := row_sub G (f := f) hv
  have huV := hBV hub
  have hAV := row_sub G (f := f) huV
  apply probe_spec G hr hc ho he ha huV
  intro _ hA
  apply probe_spec G hr hc ho he ha hv
  intro _ hB
  let A := cliqueOf G V f u
  let B := cliqueOf G V f v
  have hAc : A.card = r - 1 := size G hr h huV
  have hBc : B.card = r - 1 := size G hr h hv
  have he' : A ≠ B := by
    intro e
    apply hne
    unfold tag
    have heq (X Y : Finset (Fin n)) (hX : X.Nonempty) (hY : Y.Nonempty)
        (e : X = Y) : X.min' hX = Y.min' hY := by subst Y; rfl
    exact heq A B ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_self _ _⟩ e
  have hn : (A \ B).Nonempty := by
    by_contra hz
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hz
    exact he' (eq_of_subset_of_card_le hz (by omega))
  have hua : u ∈ A := mem_insert_self u _
  have hsub : (A ∪ B).erase u ⊆ nbrsIn G V u := by
    intro z hz
    obtain ⟨hzu, hm⟩ := mem_erase.mp hz
    rcases mem_union.mp hm with hm | hm
    · exact (mem_nbrsIn G).mpr ⟨hAV hm, hA u hua z hm hzu.symm⟩
    · exact (mem_nbrsIn G).mpr ⟨hBV hm, hB u hub z hm hzu.symm⟩
  have hle := card_le_card hsub
  rw [card_erase_of_mem (mem_union_left _ hua)] at hle
  have hpos : 1 ≤ (A ∪ B).card := card_pos.mpr ⟨u, mem_union_left _ hua⟩
  have heq := card_union_add_card_inter A B
  have hd : (nbrsIn G V u).card = r := h.reg u huV
  have ht : 3 ≤ (A ∩ B).card := by omega
  exact contact_spec G hr hc ho he ha h hAV hBV hA hB hBc ht (picked hn u)

def switch (V : Finset (Fin n)) (f : Fin n → Fin r) (v : Fin n) : Answer n r :=
  let D := nbrsIn G V v \ outNbrsDf G V f v
  let x := pick D v
  let y := pick (D.erase x) v
  let z := pick ((cliqueOf G V f x).erase x) v
  let g := swapColors f x z
  front G V g fun _ => probe G V g y (fun _ => (none, none))

set_option maxHeartbeats 1400000 in
theorem switch_spec (hr : 6 ≤ r) (hc : V.card = r * s)
    (ho : HasOreOn G V (2 * r)) (heq : IsEqualOn G V r f)
    (h : Regular G V f) (hb : Closed G V f) {v} (hvC : v ∈ V) :
    Solved G V (switch G V f v) := by
  have hout_eq_Q (u) (hu : u ∈ V) : outNbrsDf G V f u = (cliqueOf G V f u).erase u := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨hne, hm⟩ := mem_erase.mp hw
      have hp := (closed_mutual G hb hu hm hne).2
      exact mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hp.2.1, hp.2.2.1⟩, hp⟩
    · have huq : u ∈ cliqueOf G V f u := mem_insert_self _ _
      rw [card_erase_of_mem huq, size G hr h hu, (h.arcs u hu).1]
      omega
  have hQdisj (u) (hu : u ∈ V) (huv : u ∉ cliqueOf G V f v) :
      Disjoint (cliqueOf G V f u) (cliqueOf G V f v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    have e := (hb u hu w hw).symm.trans (hb v hvC w hw')
    exact huv (e ▸ mem_insert_self u _)
  let D := nbrsIn G V v \ outNbrsDf G V f v
  obtain ⟨a, b, hab, _, _, hfab, hd, _⟩ := h.dup v hvC
  have hd2 : D.card = 2 := by unfold D; rw [hd, card_pair hab]
  let x := pick D v
  let y := pick (D.erase x) v
  have hxd : x ∈ D := picked (card_pos.mp (by omega)) v
  have hym : y ∈ D.erase x := picked (card_pos.mp (by rw [card_erase_of_mem hxd, hd2]; decide)) v
  obtain ⟨hyx, hyd⟩ := mem_erase.mp hym
  have hxy := hyx.symm
  have hxN := (mem_sdiff.mp hxd).1
  have hyN := (mem_sdiff.mp hyd).1
  have hvdiff : D = {x, y} :=
    (eq_of_subset_of_card_le (insert_subset hxd (singleton_subset_iff.mpr hyd))
      (by rw [card_pair hxy, hd2])).symm
  have hd' : D = {a, b} := hd
  have hsame (w) (hw : w ∈ D) : f w = f b := by
    rw [hd'] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with h' | h'
    · exact (congrArg f h').trans hfab
    · exact congrArg f h'
  have hfxy := (hsame x hxd).trans (hsame y hyd).symm
  have ⟨hxV, hvx⟩ := (mem_nbrsIn G).mp hxN
  have ⟨hyV, hvy⟩ := (mem_nbrsIn G).mp hyN
  have hxNotQv : x ∉ cliqueOf G V f v := fun hm =>
    (mem_sdiff.mp hxd).2 (hout_eq_Q v hvC ▸ mem_erase.mpr ⟨(G.ne_of_adj hvx).symm, hm⟩)
  have hyNotQv : y ∉ cliqueOf G V f v := fun hm =>
    (mem_sdiff.mp hyd).2 (hout_eq_Q v hvC ▸ mem_erase.mpr ⟨(G.ne_of_adj hvy).symm, hm⟩)
  have hQx_disj_Qv := hQdisj x hxV hxNotQv
  have hQy_disj_Qv := hQdisj y hyV hyNotQv
  let x' := pick ((cliqueOf G V f x).erase x) v
  have hx'm : x' ∈ (cliqueOf G V f x).erase x := picked (card_pos.mp (by
    have hxq : x ∈ cliqueOf G V f x := mem_insert_self _ _
    rw [card_erase_of_mem hxq, size G hr h hxV]
    omega)) v
  obtain ⟨hx'x, hx'Qx⟩ := mem_erase.mp hx'm
  have hx'V := row_sub G hxV hx'Qx
  have hmut := (show IsMutualPair G V f x x' from
    ⟨(closed_mutual G hb hxV hx'Qx hx'x).2, (closed_mutual G hb hxV hx'Qx hx'x).1⟩)
  have hna_vx' : ¬ G.Adj v x' := fun hadj => by
    have hx'N : x' ∈ nbrsIn G V v := (mem_nbrsIn G).mpr ⟨hx'V, hadj⟩
    have hx'NO : x' ∉ outNbrsDf G V f v := fun ho =>
      Finset.disjoint_left.mp hQx_disj_Qv hx'Qx (Finset.mem_of_mem_erase (hout_eq_Q v hvC ▸ ho))
    have hx'xy : x' ∈ ({x, y} : Finset (Fin n)) := hvdiff ▸ Finset.mem_sdiff.mpr ⟨hx'N, hx'NO⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'xy
    have h := hx'xy.resolve_left hx'x
    exact heq.1 x hxV x' hx'V hmut.1.2.2.1 (hfxy.trans (congrArg f h.symm))
  let f1 := swapColors f x x'
  have heq1 := (swapColors_mutual_equal G heq hmut).1
  apply front_spec G hr hc ho heq1
  intro ha h1
  apply probe_spec G hr hc ho heq1 ha hyV
  intro _ hqy
  exfalso
  have hf1_v_y : PointsTo G V f1 v y := by
    have hyx' : y ≠ x' := fun h => heq.1 x hxV x' hx'V hmut.1.2.2.1 (hfxy.trans (h ▸ rfl))
    have hf1_y : f1 y = f y := by unfold f1 swapColors; rw [Function.update_of_ne hyx', Function.update_of_ne hxy.symm]
    refine ⟨hvC, hyV, hvy, fun w hw hfw => ?_⟩
    by_cases hwx : w = x
    · subst w
      have hf1_x : f1 x = f x' := by unfold f1 swapColors; rw [Function.update_of_ne hx'x.symm, Function.update_self]
      rw [hf1_x, hf1_y, ← hfxy] at hfw
      exact absurd hfw.symm (heq.1 x hxV x' hx'V hmut.1.2.2.1)
    · have hwx' : w ≠ x' := fun h => hna_vx' (h ▸ ((mem_nbrsIn G).mp hw).2)
      have hf1_w : f1 w = f w := by unfold f1 swapColors; rw [Function.update_of_ne hwx', Function.update_of_ne hwx]
      rw [hf1_w, hf1_y] at hfw
      by_cases hwo : w ∈ outNbrsDf G V f v
      · exfalso
        have hwy : w = y := ((Finset.mem_filter.mp hwo).2.2.2.2 y hyN hfw.symm).symm
        exact hyNotQv (hwy ▸ Finset.mem_of_mem_erase (hout_eq_Q v hvC ▸ hwo))
      · have hwxy : w ∈ ({x, y} : Finset (Fin n)) := hvdiff ▸ Finset.mem_sdiff.mpr ⟨hw, hwo⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwxy
        exact hwxy.resolve_left hwx
  -- Therefore `cliqueOf G V f1 y` is an `(r - 1)`-clique (card `≥ 3`) containing BOTH `v` and `y`!
  -- Pick a 3rd vertex `z ∈ cliqueOf G V f1 y \ {v, y}`: `z` sees both `v` and `y`, so `z ∈ cliqueOf G V f v`!
  -- Then `v, z ∈ nbrsIn G V y \ outNbrsDf G V f y`, forcing `f v = f z`, contradicting `G.Adj v z`!
  have hv_in_Qy1 : v ∈ cliqueOf G V f1 y :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hvC, hvy.symm⟩, hf1_v_y⟩)
  have hvy_ne : v ≠ y := G.ne_of_adj hvy
  have hex_z : ((cliqueOf G V f1 y).erase y |>.erase v).Nonempty := Finset.card_pos.mp (by
    have hcard : (cliqueOf G V f1 y).card = r - 1 := size G hr h1 hyV
    have hy : y ∈ cliqueOf G V f1 y := Finset.mem_insert_self y _
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvy_ne, hv_in_Qy1⟩),
        Finset.card_erase_of_mem hy, hcard]
    omega)
  obtain ⟨z, hz⟩ := hex_z
  have ⟨hzv, hze⟩ := Finset.mem_erase.mp hz
  have ⟨hzy, hzQy1⟩ := Finset.mem_erase.mp hze
  have hvz : G.Adj v z := hqy v hv_in_Qy1 z hzQy1 hzv.symm
  have hyz : G.Adj y z := hqy y (Finset.mem_insert_self y _) z hzQy1 hzy.symm
  have hzV : z ∈ V := by
    rcases Finset.mem_insert.mp hzQy1 with rfl | hz'
    · exact hyV
    · exact ((mem_nbrsIn G).mp (Finset.mem_filter.mp hz').1).1
  have hz_in_Qv : z ∈ cliqueOf G V f v := by
    by_contra hzNQ
    have hzNO : z ∉ outNbrsDf G V f v := fun h => hzNQ (Finset.mem_of_mem_erase (hout_eq_Q v hvC ▸ h))
    have hzxy : z ∈ ({x, y} : Finset (Fin n)) := hvdiff ▸ Finset.mem_sdiff.mpr ⟨(mem_nbrsIn G).mpr ⟨hzV, hvz⟩, hzNO⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzxy
    have hzx := hzxy.resolve_right hzy
    exact heq.1 z hzV y hyV hyz.symm ((congrArg f hzx).trans hfxy)
  obtain ⟨a, b, _, _, _, hfab, hydiff, _⟩ := h.dup y hyV
  have hv_no_y : v ∈ ({a, b} : Finset (Fin n)) := hydiff ▸ Finset.mem_sdiff.mpr
    ⟨(mem_nbrsIn G).mpr ⟨hvC, hvy.symm⟩, fun ho =>
      Finset.disjoint_left.mp hQy_disj_Qv (Finset.mem_of_mem_erase (hout_eq_Q y hyV ▸ ho)) (Finset.mem_insert_self v _)⟩
  have hz_no_y : z ∈ ({a, b} : Finset (Fin n)) := hydiff ▸ Finset.mem_sdiff.mpr
    ⟨(mem_nbrsIn G).mpr ⟨hzV, hyz⟩, fun ho =>
      Finset.disjoint_left.mp hQy_disj_Qv (Finset.mem_of_mem_erase (hout_eq_Q y hyV ▸ ho)) hz_in_Qv⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv_no_y hz_no_y
  have hfvz : f v = f z := by rcases hv_no_y with rfl | rfl <;> rcases hz_no_y with rfl | rfl <;> simp [hfab]
  exact heq.1 v hvC z hzV hvz hfvz

def large (V : Finset (Fin n)) (f : Fin n → Fin r) : Answer n r :=
  front G V f fun _ =>
    let bad := V.filter fun v => (cross G V f v).Nonempty
    if h : bad.Nonempty then
      let v := bad.min' h
      overlap G V f (pick (cross G V f v) v) v
    else if hv : V.Nonempty then switch G V f (V.min' hv) else (none, none)

theorem large_spec (hr : 6 ≤ r) (hc : V.card = r * s)
    (ho : HasOreOn G V (2 * r)) (he : IsEqualOn G V r f) (hv : V.Nonempty) :
    Solved G V (large G V f) := by
  unfold large
  apply front_spec G hr hc ho he
  intro ha h
  dsimp only
  split
  next hn =>
    obtain ⟨hm, hu⟩ := mem_filter.mp (min'_mem _ hn)
    exact overlap_spec G hr hc ho he ha h hm (picked hu _)
  next hn =>
    have hb := blocks G hr h (fun v hm hbad => hn ⟨v, mem_filter.mpr ⟨hm, hbad⟩⟩)
    exact switch_spec G hr hc ho he h hb (min'_mem _ hv)

def start (V : Finset (Fin n)) (f : Fin n → Fin r) : Answer n r :=
  if 6 ≤ r then large G V f else
  match tryLocalMoves G V r f with
  | some g => (some g, none)
  | none => (none, findRCliqueDegLe G V r)

theorem start_spec (hr : 3 ≤ r) (hc : V.card = r * s)
    (ho : HasOreOn G V (2 * r)) (he : IsEqualOn G V r f) (hv : V.Nonempty) :
    let a := start G V f
    (∀ g, a.1 = some g → IsNearOn G V r g) ∧
    (a.1 = none → (∀ v ∈ V, degIn G V v ≤ r) ∧
      (∀ Q, a.2 = some Q → Q ⊆ V ∧ Q.card = r ∧ IsCliqueIn G Q) ∧
      (a.2 = none → r ≤ 5 ∧ tryLocalMoves G V r f = none ∧
        ∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q)) := by
  unfold start
  by_cases h6 : 6 ≤ r
  · rw [ite_eq_left h6]
    have h := large_spec G h6 hc ho he hv
    refine ⟨h.1, fun hn => ?_⟩
    obtain ⟨hd, Q, hq, hs⟩ := h.2 hn
    exact ⟨hd, fun P hp => (Option.some.inj (hq.symm.trans hp)) ▸ hs,
      fun h' => (Option.some_ne_none _ (hq.symm.trans h')).elim⟩
  rw [ite_eq_right h6]
  cases hm : tryLocalMoves G V r f with
  | some g =>
    exact ⟨(hit G (tryLocalMoves_sound G (by omega) hc he hm)).1, fun h => by cases h⟩
  | none =>
    have hd := (tryLocalMoves_none_spec G hr ho he.1 hm).2.2.1
    have h := findRCliqueDegLe_spec G (by omega) hd (kFree_succ_of_properOn G he.1)
    refine ⟨(fun _ he' => by cases he'), fun _ => ⟨hd, h.1, fun hn => ⟨by omega, rfl, h.2 hn⟩⟩⟩

end KKMS.LargeBlocks
