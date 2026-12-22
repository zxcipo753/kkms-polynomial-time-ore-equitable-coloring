module

public import KKOre.Obstructions
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
open scoped Finset
namespace KKOre.Full
noncomputable section

set_option maxHeartbeats 2200000
universe u
variable {V : Type u} {G : SimpleGraph V} {S T U : Finset V}
  {b t w s n r : ℕ} {z : Fin t ↪ V}

lemma hall_on {α β : Type*} [Nonempty β] (A : Finset α) (L : α → Finset β)
    (hall : ∀ B ⊆ A, B.card ≤ (B.biUnion L).card) :
    ∃ f : α → β, Set.InjOn f (A : Set α) ∧ ∀ v ∈ A, f v ∈ L v := by
  have hh : ∀ B : Finset A, B.card ≤ (B.biUnion fun a => L a.val).card := by
    intro B
    let e : A ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
    have le := hall (B.map e) (by
      intro a ha
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp ha
      exact v.property)
    rw [Finset.card_map] at le
    apply le.trans
    apply Finset.card_le_card
    intro a ha
    obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_biUnion.mpr ⟨v,hv,h⟩
  obtain ⟨f,hf,ok⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun a : A => L a.val)).mp hh
  let g := fun x => if h : x ∈ A then f ⟨x,h⟩ else Classical.arbitrary β
  have eq : ∀ x (hx : x ∈ A), g x = f ⟨x,hx⟩ := fun x hx => by simp [g,hx]
  refine ⟨g,?_,fun x hx => by rw [eq x hx]; exact ok _⟩
  intro x hx y hy h
  rw [eq x hx,eq y hy] at h
  exact congrArg Subtype.val (hf h)

lemma last_outside {A : Finset (Fin t)} (h : A ≠ Finset.univ) :
    ∃ j ∉ A, t-1-j.val ≤ A.card := by
  have hn : (Aᶜ).Nonempty := by
    by_contra ha
    exact h (Finset.eq_univ_of_forall fun i => by
      by_contra hi
      exact ha ⟨i,Finset.mem_compl.mpr hi⟩)
  let j := (Aᶜ).max' hn
  have sub : Finset.Ioi j ⊆ A := by
    intro i hi
    by_contra ha
    exact not_lt.mpr (Finset.le_max' _ _ (Finset.mem_compl.mpr ha)) (Finset.mem_Ioi.mp hi)
  exact ⟨j,Finset.mem_compl.mp (Finset.max'_mem _ hn),by
    simpa only [Fin.card_Ioi] using Finset.card_le_card sub⟩

section
variable [Fintype V] [DecidableRel G.Adj]

def Ordered (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (z : Fin t ↪ V)
    (b w : ℕ) := ∀ i, degIn G S (z i) ≤ 2*b + (t-1-i.val)*w

def Serves (G : SimpleGraph V) (z : Fin t ↪ V) (D : Finset V) (i : Fin t) :=
  ∃ v ∈ D, ¬ G.Adj (z i) v

lemma assign (ht : 0 < t) (hb : 0 < b) (hw : 0 < w)
    (ho : Ore G S b) (hd : Ordered G S z b w)
    (hs : ∀ D ∈ blocks G S b, ∃ i, Serves G z D i)
    (q : Fin t → ℕ) (floor : ∀ i, w ≤ q i) (cap : (blocks G S b).card ≤ ∑ i, q i) :
    ∃ a : Finset V → Fin t, (∀ D ∈ blocks G S b, Serves G z D (a D)) ∧
      ∀ i, ((blocks G S b).filter fun D => a D = i).card ≤ q i := by
  let L := fun D => Finset.univ.filter (Serves G z D)
  let slots := fun i : Fin t => (Finset.range (q i)).image (Prod.mk i)
  let R := fun D => (L D).biUnion slots
  have slot : ∀ i (p : Fin t × ℕ), p ∈ slots i ↔ p.1 = i ∧ p.2 < q i := by
    intro i p
    rcases p with ⟨j,a⟩
    constructor
    · intro h
      obtain ⟨k,hk,e⟩ := Finset.mem_image.mp h
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      exact ⟨e₁.symm,e₂ ▸ Finset.mem_range.mp hk⟩
    rintro ⟨h,h'⟩
    change j = i at h
    subst j
    exact Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr h',rfl⟩
  have count : ∀ i, (slots i).card = q i := fun i => by
    unfold slots
    rw [Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),Finset.card_range]
  have hall : ∀ F ⊆ blocks G S b, F.card ≤ (F.biUnion R).card := by
    intro F sub
    let A := F.biUnion L
    have eq : F.biUnion R = A.biUnion slots := by
      ext x
      simp only [R,A,Finset.mem_biUnion]
      constructor
      · rintro ⟨D,hD,i,hi,hx⟩
        exact ⟨i,⟨D,hD,hi⟩,hx⟩
      rintro ⟨i,⟨D,hD,hi⟩,hx⟩
      exact ⟨D,hD,i,hi,hx⟩
    have dis : (A : Set (Fin t)).PairwiseDisjoint slots := by
      intro i _ j _ ne
      exact Finset.disjoint_left.mpr fun x h h' =>
        ne (((slot i x).mp h).1.symm.trans ((slot j x).mp h').1)
    rw [eq,Finset.card_biUnion dis,Finset.sum_congr rfl (fun i _ => count i)]
    by_cases empty : F.Nonempty
    · obtain ⟨D,hD⟩ := empty
      obtain ⟨i,hi⟩ := hs D (sub hD)
      have pos : 0 < A.card := Finset.card_pos.mpr ⟨i,
        Finset.mem_biUnion.mpr ⟨D,hD,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩⟩
      by_cases full : A = Finset.univ
      · rw [full]
        exact (Finset.card_le_card sub).trans cap
      obtain ⟨j,hj,lim⟩ := last_outside full
      have all : ∀ B ∈ F, B ⊆ N_in G S (z j) := by
        intro B hB v hv
        refine adj_in.mpr ⟨?_,(in_blocks.mp (sub hB)).1 hv⟩
        by_contra hn
        exact hj (Finset.mem_biUnion.mpr ⟨B,hB,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,hn⟩⟩)
      have le : F.card*(b+1) ≤ degIn G S (z j) :=
        blocks_bound hb ho F sub all (fun _ h => block_size hb ho (sub h))
      have hdeg := (hd j).trans (Nat.add_le_add_left (Nat.mul_le_mul_right w lim) _)
      apply le_trans (b := A.card*w) _ (by
        simpa using (Finset.sum_le_sum (s := A) (f := fun _ => w) (g := q) (fun i _ => floor i)))
      by_contra! gt
      have := Nat.mul_le_mul_right (b+1) (show A.card*w + 1 ≤ F.card by omega)
      have lp : 1 ≤ A.card*w := Nat.mul_pos pos hw
      have := Nat.mul_le_mul_left b lp
      nlinarith
    rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty]
    exact Nat.zero_le _
  have : Nonempty (Fin t × ℕ) := ⟨⟨⟨0,ht⟩,0⟩⟩
  obtain ⟨f,hf,h⟩ := hall_on _ R (by convert hall)
  have mem : ∀ D ∈ blocks G S b, Serves G z D (f D).1 ∧ f D ∈ slots (f D).1 := by
    intro D hD
    obtain ⟨i,hi,h'⟩ := Finset.mem_biUnion.mp (h D hD)
    rw [((slot i _).mp h').1]
    exact ⟨(Finset.mem_filter.mp hi).2,h'⟩
  refine ⟨fun D => (f D).1,fun D hD => (mem D hD).1,fun i => ?_⟩
  rw [← count i]
  apply Finset.card_le_card_of_injOn f
  · intro D hD
    obtain ⟨hd',he⟩ := Finset.mem_filter.mp hD
    rw [← he]
    exact (mem D hd').2
  exact fun _ ha _ hz => hf (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hz).1

/-- Match at least |S| - 2b vertices, retaining a previously matched set P.
The 2b extra places represent vertices to leave for the remaining colors. -/
lemma augment (ht : 0 < t) (hd : Ordered G S z b 1) (size : S.card ≤ 2*b+t)
    (P : Finset V) (f : V → Fin t) (inj : Set.InjOn f (P : Set V))
    (ok : ∀ v ∈ P, ¬ G.Adj (z (f v)) v) :
    ∃ T ⊆ S, P ⊆ S → P ⊆ T ∧ S.card ≤ T.card + 2*b ∧
      ∃ g : V → Fin t, Set.InjOn g (T : Set V) ∧ ∀ v ∈ T, ¬ G.Adj (z (g v)) v := by
  let R := fun v => Finset.univ.filter (fun i => ¬ G.Adj (z i) v)
  let L := fun v => (Finset.univ : Finset (Fin t ⊕ Fin (2*b))).filter
    (Sum.elim (fun i => i ∈ R v) (fun _ => v ∉ P))
  have hall : ∀ B ⊆ S, B.card ≤ (B.biUnion L).card := by
    intro B sub
    let A := B.biUnion R
    let I := A.image (Sum.inl : Fin t → Fin t ⊕ Fin (2*b))
    have ci : I.card = A.card := Finset.card_image_of_injective _ Sum.inl_injective
    have si : I ⊆ B.biUnion L := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v,hv,h⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    by_cases all : B ⊆ P
    · apply le_trans _ (Finset.card_le_card si)
      rw [ci]
      exact Finset.card_le_card_of_injOn f (fun v hv =>
        Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok v (all hv)⟩⟩)
        (fun _ hx _ hy => inj (all hx) (all hy))
    obtain ⟨v,hv,nv⟩ := Finset.not_subset.mp all
    let J := Finset.univ.image (Sum.inr : Fin (2*b) → Fin t ⊕ Fin (2*b))
    have cj : J.card = 2*b := by
      unfold J
      rw [Finset.card_image_of_injective _ Sum.inr_injective,Finset.card_univ,Fintype.card_fin]
    have sj : J ⊆ B.biUnion L := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nv⟩⟩
    have dis : Disjoint I J := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      simp [J] at hb
    apply le_trans _ (Finset.card_le_card (Finset.union_subset si sj))
    rw [Finset.card_union_of_disjoint dis,ci,cj]
    by_cases full : A = Finset.univ
    · rw [full,Finset.card_univ,Fintype.card_fin,Nat.add_comm]
      exact (Finset.card_le_card sub).trans size
    obtain ⟨i,ni,hi⟩ := last_outside full
    have sub' : B ⊆ N_in G S (z i) := by
      intro x hx
      refine adj_in.mpr ⟨?_,sub hx⟩
      by_contra h
      exact ni (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    have := (Finset.card_le_card sub').trans (hd i)
    omega
  have : Nonempty (Fin t ⊕ Fin (2*b)) := ⟨.inl ⟨0,ht⟩⟩
  obtain ⟨m,hm,hm'⟩ := hall_on _ L (by convert hall)
  let T := S.filter fun v => ∃ i, m v = Sum.inl i
  let g := fun v => Sum.elim id (fun _ => (⟨0,ht⟩ : Fin t)) (m v)
  have sub : T ⊆ S := Finset.filter_subset _ _
  have eq : ∀ v ∈ T, m v = Sum.inl (g v) := by
    intro v hv
    obtain ⟨i,e⟩ := (Finset.mem_filter.mp hv).2
    simp [g,e]
  refine ⟨T,sub,fun ps => ⟨?_,?_,g,?_,?_⟩⟩
  · intro v hv
    refine Finset.mem_filter.mpr ⟨ps hv,?_⟩
    have h := (Finset.mem_filter.mp (hm' v (ps hv))).2
    cases he : m v with
    | inl i => exact ⟨i,rfl⟩
    | inr i => rw [he] at h; exact (h hv).elim
  · let h := fun v => Sum.elim (fun _ => (0 : ℕ)) Fin.val (m v)
    have e : ∀ v ∈ S \ T, ∃ i : Fin (2*b), m v = .inr i := by
      intro v hv
      obtain ⟨a,d⟩ := Finset.mem_sdiff.mp hv
      cases he : m v with
      | inl i => exact (d (Finset.mem_filter.mpr ⟨a,i,he⟩)).elim
      | inr i => exact ⟨i,rfl⟩
    have le : (S \ T).card ≤ (Finset.range (2*b)).card := by
      apply Finset.card_le_card_of_injOn h
      · intro v hv
        obtain ⟨i,hi⟩ := e v hv
        simp [h, hi]
      intro x hx y hy he
      obtain ⟨i,hi⟩ := e x hx
      obtain ⟨j,hj⟩ := e y hy
      have ij : i = j := Fin.ext (by simpa [h,hi,hj] using he)
      apply hm (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
      rw [hi,hj,ij]
    have := Finset.card_sdiff_add_card_eq_card sub
    rw [Finset.card_range] at le
    omega
  · intro x hx y hy e
    apply hm (sub hx) (sub hy)
    rw [eq x hx,eq y hy,e]
  intro v hv
  have h := (Finset.mem_filter.mp (hm' v (sub hv))).2
  rw [eq v hv] at h
  exact (Finset.mem_filter.mp (show g v ∈ R v from h)).2

end

def Plan (G : SimpleGraph V) (S : Finset V) (z : Fin t ↪ V) (b s : ℕ) : Prop :=
  ∃ U ⊆ S, ∃ f : V → Fin t, Part G U f ∧
    (∀ v ∈ U, ¬ G.Adj (z (f v)) v) ∧
    (∀ i, s ≤ mass U f i + 1 ∧ mass U f i ≤ s) ∧
    (∀ D ∈ blocks G S b, ∃ v ∈ D, v ∈ U) ∧
    b*s ≤ (S \ U).card ∧ (S \ U).card ≤ b*(s+1)

section
variable [Fintype V] [DecidableRel G.Adj]

lemma small_plan (ht : 0 < t) (hb : 0 < b) (ho : Ore G S b)
    (hd : Ordered G S z b 1) (hs : ∀ D ∈ blocks G S b, ∃ i, Serves G z D i)
    (sz : b < S.card) (up : S.card < 2*b+t) : Plan G S z b 1 := by
  let F := blocks G S b
  have le : F.card*(b+1) ≤ S.card := count_blocks hb ho
  have cap : F.card ≤ t*1 := by
    by_contra! h
    have h' : t+1 ≤ F.card := by omega
    have := Nat.mul_le_mul_right (b+1) h'
    have := Nat.mul_le_mul_right b (show 1 ≤ t from ht)
    nlinarith
  obtain ⟨a,ha,ca⟩ := assign ht hb (by omega) ho hd hs (fun _ => 1) (fun _ => le_rfl) (by simpa using cap)
  have pick : ∀ D : F, ∃ v ∈ D.val, ¬ G.Adj (z (a D.val)) v := fun D => ha _ D.property
  choose p hp miss using pick
  let P := Finset.univ.image p
  have ps : P ⊆ S := by
    intro v hv
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hv
    exact (in_blocks.mp D.property).1 (hp D)
  have pinj : Function.Injective p := by
    intro D E he
    by_contra hn
    exact Finset.disjoint_left.mp
      (blocks_disjoint hb ho D.property E.property (fun h => hn (Subtype.ext h)))
      (hp D) (he.symm ▸ hp E)
  let f : V → Fin t := fun x =>
    if h : x ∈ P then a (Finset.mem_image.mp h).choose.val else ⟨0,ht⟩
  have fp : ∀ D : F, f (p D) = a D.val := by
    intro D
    have h : p D ∈ P := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    have e := pinj (Finset.mem_image.mp h).choose_spec.2
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true h), e]
  have inj : Set.InjOn f (P : Set V) := by
    intro x hx y hy e
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨E,_,rfl⟩ := Finset.mem_image.mp hy
    rw [fp,fp] at e
    exact congrArg p (Subtype.ext (Finset.card_le_one.mp (ca (a E.val))
      _ (Finset.mem_filter.mpr ⟨D.property,e⟩) _ (Finset.mem_filter.mpr ⟨E.property,rfl⟩)))
  have ok : ∀ v ∈ P, ¬ G.Adj (z (f v)) v := by
    intro v hv
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hv
    rw [fp]; exact miss D
  obtain ⟨T,ts,ht'⟩ := augment ht hd up.le P f inj ok
  obtain ⟨pt,lo,g,hg,mg⟩ := ht' ps
  have cp : P.card ≤ S.card-b := by
    have h : P.card ≤ F.card := Finset.card_image_le.trans (by simp)
    by_cases hz : F.card = 0
    · omega
    have := Nat.mul_le_mul_right b (show 1 ≤ F.card by omega)
    rw [Nat.mul_add,Nat.mul_one] at le
    omega
  obtain ⟨U,pu,ut,cu⟩ := Finset.exists_subsuperset_card_eq pt
    (le_min cp (Finset.card_le_card pt)) (min_le_right _ _)
  have us := ut.trans ts
  refine ⟨U,us,g,fun _ hx _ hy h e => h.ne (hg (ut hx) (ut hy) e),fun x hx => mg x (ut hx),
    fun i => ⟨by omega,?_⟩,?_,?_,?_⟩
  · apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨ux,ex⟩ := Finset.mem_filter.mp hx
    obtain ⟨uy,ey⟩ := Finset.mem_filter.mp hy
    exact hg (ut ux) (ut uy) (ex.trans ey.symm)
  · intro D hD
    exact ⟨p ⟨D,hD⟩,hp _,pu (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)⟩
  · rw [Finset.card_sdiff_of_subset us]; omega
  rw [Finset.card_sdiff_of_subset us]; omega

/-- Fill a suffix of the reserved classes. A component that has already
lost a vertex need not be represented again. -/
lemma fill (hb : 0 < b) (_hw : 0 < w) (ho : Ore G S b) (hd : Ordered G S z b w)
    (a : Finset V → Fin t) (serve : ∀ D ∈ blocks G S b, Serves G z D (a D))
    (q : Fin t → ℕ) (_mon : Monotone q) (cap : ∀ i, w ≤ q i)
    (ca : ∀ i, ((blocks G S b).filter fun D => a D = i).card ≤ q i)
    (n : ℕ) (lower : ∀ i, b*(q i+1) ≤ n)
    (J : Finset (Fin t)) (suffix : ∀ i ∈ J, ∀ j, i < j → j ∈ J)
    (T : Finset V) (ts : T ⊆ S) (sz : T.card = n + ∑ i ∈ J, q i) :
    ∃ U ⊆ T, ∃ f : V → Fin t, Part G U f ∧
      (∀ v ∈ U, f v ∈ J ∧ ¬ G.Adj (z (f v)) v) ∧
      (∀ i ∈ J, mass U f i = q i) ∧
      ∀ D ∈ blocks G S b, D ⊆ T → a D ∈ J → ∃ v ∈ D, v ∈ U := by
  induction J using Finset.strongInductionOn generalizing T with
  | _ J ih =>
    by_cases hJ : J.Nonempty
    case neg =>
      have ht : 0 < t := by
        have h' := (a ∅).isLt
        omega
      exact ⟨∅,Finset.empty_subset _,fun _ => ⟨0,ht⟩,by simp [Part],by simp,
        fun i hi => (hJ ⟨i,hi⟩).elim,fun _ _ _ h => (hJ ⟨_,h⟩).elim⟩
    let i := J.min' hJ
    have hi : i ∈ J := Finset.min'_mem J hJ
    let K := J.erase i
    have ki : K = Finset.Ioi i := by
      ext j
      rw [Finset.mem_erase,Finset.mem_Ioi]
      exact ⟨fun h => lt_of_le_of_ne (Finset.min'_le _ _ h.2) (Ne.symm h.1),
        fun h => ⟨Ne.symm h.ne,suffix i hi j h⟩⟩
    have decomp : T.card = n + ((∑ j ∈ K, q j) + q i) := by
      unfold K
      rw [Finset.sum_erase_add _ _ hi,sz]
    have sum : (t-1-i.val)*w ≤ ∑ j ∈ K, q j := by
      calc
        _ = ∑ _j ∈ K, w := by simp [ki]
        _ ≤ _ := Finset.sum_le_sum (fun j _ => cap j)
    let A := T \ N_in G S (z i)
    obtain ⟨I,hI⟩ := max_ind G A
    have as' : A ⊆ S := Finset.sdiff_subset.trans ts
    obtain ⟨c,hc⟩ := ore_greedy (ore_sub ho as')
    have large : q i ≤ I.card := by
      have count := max_ind_size hI hc
      have miss : T.card ≤ A.card + degIn G S (z i) :=
        Finset.card_le_card_sdiff_add_card (s := T) (t := N_in G S (z i))
      have hd' := hd i
      have := lower i
      by_contra! h
      have := Nat.mul_le_mul_left (b+1) (show I.card+1 ≤ q i by omega)
      nlinarith
    let F := (blocks G S b).filter fun D => D ⊆ T ∧ a D = i
    have cf : F.card ≤ q i := le_trans (Finset.card_le_card (fun _ h =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.2⟩)) (ca i)
    have meet : ∀ D ∈ F, ∃ v ∈ I, v ∈ D := by
      intro D hD
      obtain ⟨hd',dt,eq⟩ := Finset.mem_filter.mp hD
      obtain ⟨v,hv,ne⟩ := serve D hd'
      rw [eq] at ne
      have va : v ∈ A := Finset.mem_sdiff.mpr ⟨dt hv,fun h => ne (adj_in.mp h).1⟩
      obtain ⟨y,hy,h⟩ := dominates hI va
      refine ⟨y,hy,?_⟩
      rcases h with rfl|e
      · exact hv
      exact block_closed hb ho hd' _ hv y (as' (hI.1 hy)) e
    obtain ⟨B,bi,bs,hit⟩ := trim cf large meet
    have bt : B ⊆ T := bi.trans (hI.1.trans Finset.sdiff_subset)
    have suffixK : ∀ p ∈ K, ∀ j, p < j → j ∈ K := by
      rw [ki]
      exact fun _ hp _ hj => Finset.mem_Ioi.mpr ((Finset.mem_Ioi.mp hp).trans hj)
    have ss : (T \ B).card = n + ∑ j ∈ K, q j := by
      rw [Finset.card_sdiff_of_subset bt,bs]; omega
    obtain ⟨U,ut,g,hg,mg,cg,ht⟩ := ih K (Finset.erase_ssubset hi) suffixK (T \ B)
      (Finset.sdiff_subset.trans ts) ss
    have dis : Disjoint B U := Disjoint.mono_right ut (away T B)
    have ni : ∀ v ∈ U, g v ≠ i := fun v hv => (Finset.mem_erase.mp (mg v hv).1).1
    obtain ⟨f,hf,szf,fb,fu⟩ := glue dis (c := fun _ => i) (G := G)
      (fun _ hx _ hy e => (hI.2.1 _ (bi hx) _ (bi hy) e).elim) hg
      (fun _ _ _ hv _ => Ne.symm (ni _ hv))
    refine ⟨B ∪ U,Finset.union_subset bt (ut.trans Finset.sdiff_subset),f,hf,?_,?_,?_⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with h|h
      · rw [fb v h]
        exact ⟨hi,fun e => (Finset.mem_sdiff.mp (hI.1 (bi h))).2
          (adj_in.mpr ⟨e,ts (bt h)⟩)⟩
      rw [fu v h]
      exact ⟨(Finset.mem_erase.mp (mg v h).1).2,(mg v h).2⟩
    · intro j hj
      rw [szf]
      by_cases e : j = i
      · subst j
        have zero : mass U g i = 0 := Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr (by intro v hv; exact ni v hv))
        rw [zero,Nat.add_zero]; simp [mass,bs]
      rw [cg j (Finset.mem_erase.mpr ⟨e,hj⟩)]
      simp [mass,Ne.symm e]
    intro D hD dt dj
    by_cases e : a D = i
    · obtain ⟨v,hv,h⟩ := hit D (Finset.mem_filter.mpr ⟨hD,dt,e⟩)
      exact ⟨v,hv,Finset.mem_union_left _ h⟩
    by_cases h : ∃ v ∈ D, v ∈ B
    · obtain ⟨v,hv,hm⟩ := h
      exact ⟨v,hv,Finset.mem_union_left _ hm⟩
    obtain ⟨v,hv,hm⟩ := ht D hD (fun y hy =>
      Finset.mem_sdiff.mpr ⟨dt hy,fun h' => h ⟨y,hy,h'⟩⟩) (Finset.mem_erase.mpr ⟨e,dj⟩)
    exact ⟨v,hv,Finset.mem_union_right _ hm⟩

end

lemma quotas (ht : 0 < t) (_hb : 0 < b) (hw : 0 < w) {m e : ℕ}
    (he : e < t+b) (sz : n = t*w + b*(w+1) + e) (cm : m*(b+1) ≤ n)
    (except : t = 1 → m ≤ w) :
    ∃ (p : ℕ) (q : Fin t → ℕ), m ≤ ∑ i, q i ∧ Monotone q ∧
      (∀ i, w ≤ q i ∧ q i ≤ w+1 ∧ b*(q i+1) ≤ p) ∧
      n = p + ∑ i, q i ∧ b*(w+1) ≤ p ∧ p ≤ b*(w+2) := by
  let l := e-b
  have lt : l < t := by unfold l; omega
  let j : Fin t := ⟨t-l-1,by omega⟩
  let q := fun i => w + if j < i then 1 else 0
  have cq : (∑ i : Fin t, q i) = t*w+l := by
    have eq : (Finset.univ.filter fun i => j < i) = Finset.Ioi j := by ext; simp
    unfold q
    rw [Finset.sum_add_distrib,Finset.sum_boole,eq,Fin.card_Ioi,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    simp [j,show t-1-(t-l-1) = l by omega]
  let p := b*(w+1)+min e b
  refine ⟨p,q,?_,?_,?_,?_,?_,?_⟩
  · rw [cq]
    by_cases one : t = 1
    · have := except one
      rw [one,one_mul]; omega
    have big : w+1 ≤ t*w := by
      have := Nat.mul_le_mul_right w (show 2 ≤ t by omega)
      omega
    by_contra! h
    have z := (Nat.mul_le_mul_right (b+1) (show t*w+l+1 ≤ m by omega)).trans cm
    have em : e ≤ l+b := by unfold l; omega
    nlinarith [Nat.mul_le_mul_left b big]
  · intro i k le
    unfold q
    split_ifs <;> omega
  · intro i
    unfold q p
    split
    next h =>
        have hh : j.val < i.val := h
        change t-l-1 < i.val at hh
        have hbe : b ≤ e := by unfold l at hh; omega
        rw [min_eq_right hbe,mul_add b (w+1) 1,mul_one]
        exact ⟨by omega,le_rfl,le_rfl⟩
    · rw [Nat.add_zero]
      exact ⟨le_rfl,by omega,Nat.le_add_right _ _⟩
  · rw [cq]; unfold p l; omega
  · exact Nat.le_add_right _ _
  unfold p
  nlinarith [min_le_right e b]

section
variable [Fintype V] [DecidableRel G.Adj]

lemma large_plan (ht : 0 < t) (hb : 0 < b) (hw : 0 < w) (ho : Ore G S b)
    (hd : Ordered G S z b w) (hs : ∀ D ∈ blocks G S b, ∃ i, Serves G z D i)
    {e : ℕ} (he : e < t+b) (sz : S.card = t*w + b*(w+1) + e) : Plan G S z b (w+1) := by
  have cm := count_blocks hb ho
  by_cases except : t = 1 → (blocks G S b).card ≤ w
  · obtain ⟨n,q,cap,mon,bounds,size,lo,hi⟩ := quotas ht hb hw he sz cm except
    obtain ⟨a,sv,ca⟩ := assign ht hb hw ho hd hs q (fun i => (bounds i).1) cap
    obtain ⟨U,us,f,hf,mf,szf,hit⟩ := fill hb hw ho hd a sv q mon
      (fun i => (bounds i).1) ca n (fun i => (bounds i).2.2) Finset.univ
      (fun _ _ _ _ => Finset.mem_univ _) S (fun _ h => h) size
    have cn : (S \ U).card = n := by
      have h : U.card = ∑ i, q i := (mass_sum U f).symm.trans (Finset.sum_congr rfl szf)
      rw [Finset.card_sdiff_of_subset us,h,size,Nat.add_sub_cancel]
    refine ⟨U,us,f,hf,fun v h => (mf v h).2,?_,fun D hD =>
      hit D hD (in_blocks.mp hD).1 (Finset.mem_univ _),by rwa [cn],by rwa [cn]⟩
    intro i
    rw [szf i (Finset.mem_univ _)]
    exact ⟨Nat.add_le_add_right (bounds i).1 _,(bounds i).2.1⟩
  push Not at except
  obtain ⟨ht',gt⟩ := except
  subst t
  rw [one_mul] at sz
  have pos : 1 ≤ e := by
    have := (Nat.mul_le_mul_right (b+1) (show w+1 ≤ (blocks G S b).card by omega)).trans cm
    nlinarith
  have eq : (blocks G S b).card = w+1 := by
    by_contra hn
    have h : w+2 ≤ (blocks G S b).card := by omega
    have := (Nat.mul_le_mul_right (b+1) h).trans cm
    nlinarith
  have pick : ∀ D : blocks G S b, ∃ v ∈ D.val, ¬ G.Adj (z 0) v := by
    intro D
    obtain ⟨i,hi⟩ := hs D.val D.property
    rw [Subsingleton.elim (0 : Fin 1) i]; exact hi
  choose p hp miss using pick
  have inj : Function.Injective p := by
    intro x y h
    by_contra hn
    exact Finset.disjoint_left.mp
      (blocks_disjoint hb ho x.property y.property (fun e => hn (Subtype.ext e)))
      (hp x) (h.symm ▸ hp y)
  let U := Finset.univ.image p
  have cu : U.card = w+1 := by
    unfold U
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,eq]
  have us : U ⊆ S := by
    intro x hx
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hx
    exact (in_blocks.mp D.property).1 (hp D)
  refine ⟨U,us,fun _ => 0,?_,?_,?_,?_,?_,?_⟩
  · intro v hv y hy a
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hv
    have ys := us hy
    obtain ⟨E,_,rfl⟩ := Finset.mem_image.mp hy
    have hh := block_closed hb ho D.property _ (hp D) _ ys a
    have ne : D.val ≠ E.val := fun h => a.ne (congrArg p (Subtype.ext h))
    exact (Finset.disjoint_left.mp (blocks_disjoint hb ho D.property E.property ne) hh (hp E)).elim
  · intro v hv
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hv
    exact miss D
  · intro i
    rw [Subsingleton.elim i 0]
    simp [mass,cu]
  · exact fun D hD => ⟨p ⟨D,hD⟩,hp _,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  · rw [Finset.card_sdiff_of_subset us,cu]; omega
  rw [Finset.card_sdiff_of_subset us,cu]
  rw [show b*(w+1+1) = b*(w+1)+b by ring]
  omega

lemma finish_plan (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u})
    (ht : 0 < t) (hb : 0 < b) (hr : t+b = r)
    (hs : S = Finset.univ \ Finset.univ.image z) (ho : Ore G S b)
    (plan : Plan G S z b s) :
    ∃ c : V → Fin r, IsEquitableColoring G r c ∧ Function.Injective (c ∘ z) := by
  let Z := Finset.univ.image z
  obtain ⟨U,us,f,hf,mf,sz,hit,lo,hi⟩ := plan
  obtain ⟨g,hg,hb'⟩ := clean_after kk hb ho hit
  let c : V → Fin t := fun v =>
    if h : v ∈ Z then (Finset.mem_image.mp h).choose else ⟨0,ht⟩
  have cz : ∀ i, c (z i) = i := by
    intro i
    have h : z i ∈ Z := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have eq := z.injective (Finset.mem_image.mp h).choose_spec.2
    dsimp only [c]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact eq
  have zc : ∀ v ∈ Z, z (c v) = v := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [cz]
  have mc : ∀ i, mass Z c i = 1 := by
    intro i
    apply Finset.card_eq_one.mpr
    refine ⟨z i,Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,cz i⟩,?_⟩⟩
    intro v hv
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hv
    exact (zc v h).symm.trans (congrArg z e)
  have zs : Disjoint Z S := hs.symm ▸ away Finset.univ Z
  obtain ⟨h,hh,mh,hz,_⟩ := glue (G := G) (Disjoint.mono_right us zs) (c := c)
    (fun x hx y hy e eq => e.ne ((zc _ hx).symm.trans ((congrArg z eq).trans (zc _ hy)))) hf
    (fun x hx y hy e eq => mf y hy (by rw [← eq,zc x hx]; exact e))
  have dis : Disjoint (Z ∪ U) (S \ U) :=
    Finset.disjoint_union_left.mpr ⟨Disjoint.mono_right Finset.sdiff_subset zs,away S U⟩
  obtain ⟨p,l,k,hp,pl,pk,all,agree⟩ := disjoint_palettes dis hh hg hr
  have eq : Z ∪ U ∪ (S \ U) = Finset.univ := by
    rw [Finset.union_assoc,sdiff_join us,hs]
    exact sdiff_join (Finset.subset_univ Z)
  rw [eq] at hp pl pk
  have range : ∀ a, s ≤ mass Finset.univ p a ∧ mass Finset.univ p a ≤ s+1 := by
    intro a
    rcases all a with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · rw [pl,mh,mc]; have := sz i; omega
    rw [pk]; exact mass_bound hb' lo hi j
  have pz : ∀ i, p (z i) = l i := by
    intro i
    have iz : z i ∈ Z := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [agree _ (Finset.mem_union_left _ iz),hz _ iz,cz]
  refine ⟨p,⟨fun x y => hp x (Finset.mem_univ _) y (Finset.mem_univ _),?_⟩,?_⟩
  · intro i j
    change mass Finset.univ p i ≤ mass Finset.univ p j + 1
    have := range i
    have := range j
    omega
  intro i j e
  exact l.injective ((pz i).symm.trans (e.trans (pz j)))

lemma ore_of_set {A : Set V} [Fintype A] (ha : (S : Set V) = A)
    (h : HasOreDegreeLe (G.induce A) (2*b)) : Ore G S b := by
  apply ore_iff.mpr
  let e : G.induce (S : Set V) ≃g G.induce A :=
    { toFun := fun v => ⟨v.val,ha ▸ v.property⟩
      invFun := fun v => ⟨v.val,ha.symm ▸ v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  intro x y a
  rw [← e.degree_eq x,← e.degree_eq y]
  exact h _ _ (e.map_adj_iff.mpr a)

lemma allocation (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (ht : 0 < t)
    (hb : 0 < b) (hr : t+b = r) (hn : r < Fintype.card V)
    (hS : S = Finset.univ \ Finset.univ.image z)
    (ho : Ore G S b) (hd : Ordered G S z b (max 1 (Fintype.card V / r - 1)))
    (hs : ∀ D ∈ blocks G S b, ∃ i, Serves G z D i) :
    ∃ c : V → Fin r, IsEquitableColoring G r c ∧ Function.Injective (c ∘ z) := by
  have count : S.card + t = Fintype.card V := by
    rw [hS]
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image z))
    rwa [Finset.card_image_of_injective _ z.injective,Finset.card_univ,Fintype.card_fin,
      Finset.card_univ] at h
  have pos : 0 < r := by omega
  have eq := Nat.mod_add_div (Fintype.card V) r
  have le := Nat.mod_lt (Fintype.card V) pos
  have div : 1 ≤ Fintype.card V / r := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  by_cases one : Fintype.card V / r = 1
  · rw [one] at hd eq
    exact finish_plan kk ht hb hr hS ho (small_plan ht hb ho hd hs (by omega) (by omega))
  let w := Fintype.card V / r - 1
  have hw : 0 < w := by unfold w; omega
  rw [max_eq_right hw] at hd
  have se : Fintype.card V / r = w+1 := by unfold w; omega
  rw [se] at eq
  have card : S.card = t*w + b*(w+1) + Fintype.card V % r := by
    nlinarith [congrArg (fun a => a*(w+1)) hr]
  exact finish_plan kk ht hb hr hS ho
    (large_plan ht hb hw ho hd hs (by omega : Fintype.card V % r < t+b) card)
end

lemma service_of_components {A : Set V} (ha : (S : Set V) = A)
    [Fintype V] [DecidableRel G.Adj] (ho : Ore G S b) (hb : 0 < b)
    (service : ∀ C : (G.induce A).ConnectedComponent,
      Exceptional ((G.induce A).induce C.supp) b →
      ∃ i, ∃ y ∈ C.supp, ¬ G.Adj (z i) y.val) :
    ∀ D ∈ blocks G S b, ∃ i, Serves G z D i := by
  subst A
  intro D hD
  obtain ⟨C,rfl⟩ := block_as_component hb ho hD
  obtain ⟨i,y,hy,h⟩ := service C (transfer (componentIso C) (in_blocks.mp hD).2.2)
  exact ⟨i,y.val,(component_mem C y).mpr hy,h⟩

theorem set_aside (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.set_aside_hall_allocation.{u} := by
  intro V _ G _ r _ hn t ht lt z
  let Z := Finset.univ.image z
  let S := Finset.univ \ Z
  let b := r-t
  have eq : (S : Set V) = (Zᶜ : Set V) := by ext; simp [S]
  dsimp only
  intro ho hd hs
  have o : Ore G S b := ore_of_set eq ho
  refine allocation kk (z := z) ht (by unfold b; omega : 0 < b)
    (by unfold b; omega) hn rfl o ?_ (service_of_components (z := z) eq o (by unfold b; omega) ?_)
  · intro i
    simpa [degIn,N_in,S,Z,b] using hd i
  intro C ex
  apply hs C
  rcases ex with h | h | ⟨two,nonbi⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  -- At Ore degree four a connected nonbipartite component is a cycle.
  have bound := ore_induce ho C.supp
  change HasOreDegreeLe _ (2*b) at bound
  rw [two] at bound
  exact Or.inr (Or.inr ⟨two,(critical_two bound C.connected_toSimpleGraph nonbi).1,nonbi⟩)

end
end KKOre.Full
