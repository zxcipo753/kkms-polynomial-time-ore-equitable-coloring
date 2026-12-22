module

public import KKOre.Remainder

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section

set_option maxHeartbeats 2200000
universe u
variable {V : Type u} {G J : SimpleGraph V} {S D Q : Finset V} {r : ℕ}

lemma choose_extra (hr : 0 < r) (h : Good G S r ∨ Near G S r) :
    ∃ (c : V → Fin r) (a : Fin r), Part G S c ∧
      Balanced (fun i => mass S c i + (if a = i then 1 else 0)) := by
  rcases h with ⟨c,hc,he⟩ | ⟨c,hc,k,a,b,ab,hs,hl,ho⟩
  · obtain ⟨a,_,le⟩ := Finset.exists_min_image Finset.univ (mass S c)
      ⟨⟨0,hr⟩,Finset.mem_univ _⟩
    refine ⟨c,a,hc,fun i j => ?_⟩
    have := le j (Finset.mem_univ _)
    have := he i j
    dsimp only
    by_cases h1 : a = i
    · subst h1
      by_cases h2 : a = j
      · subst h2; simp
      · simp [h2]; omega
    · by_cases h2 : a = j
      · subst h2; simp [h1]; omega
      · simp [h1, h2]; omega
  have range : ∀ i, k ≤ mass S c i + (if a = i then 1 else 0) ∧
      mass S c i + (if a = i then 1 else 0) ≤ k+1 := by
    intro i
    by_cases e : a = i
    · subst i; simp [hs]
    by_cases h : i = b
    · subst i; simp [ab,hl]
    simp [e,ho _ (Ne.symm e) h]
  exact ⟨c,a,hc,fun i j => by dsimp only; have := range i; have := range j; omega⟩

lemma damaged_clique (hr : 3 ≤ r) (sz : Q.card = r+1)
    (sep : ∀ x ∈ Q, ∀ y, J.Adj x y → y ∈ Q)
    {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) (ne : x ≠ y) (del : ¬ J.Adj x y)
    [Fintype V] (h : Good J (Finset.univ \ Q) r ∨ Near J (Finset.univ \ Q) r) :
    EquitablyColorableFin J r := by
  obtain ⟨c,a,hc,szc⟩ := choose_extra (by omega) h
  let A := Q.erase x
  have ya : y ∈ A := Finset.mem_erase.mpr ⟨Ne.symm ne,hy⟩
  have ca : A.card = r := by rw [Finset.card_erase_of_mem hx,sz,Nat.add_sub_cancel]
  let e : A ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,ca])
  let p := Equiv.swap (e ⟨y,ya⟩) a
  let f := fun v => if hv : v ∈ A then p (e ⟨v,hv⟩) else a
  have inj : Set.InjOn f (A : Set V) := by
    intro u hu v hv h'
    have h1 : f u = p (e ⟨u,hu⟩) := by simp [f,show u ∈ A from hu]
    have h2 : f v = p (e ⟨v,hv⟩) := by simp [f,show v ∈ A from hv]
    exact congrArg Subtype.val (e.injective (p.injective (h1.symm.trans (h'.trans h2))))
  have fx : f x = a := by simp [f,A]
  have fy : f y = a := by simp [f,ya,p]
  have sep' : ∀ v ∈ Q, J.Adj x v → f x ≠ f v := by
    intro v hv h' h''
    have va : v ∈ A := Finset.mem_erase.mpr ⟨Ne.symm h'.ne,hv⟩
    have vy := inj va ya (h''.symm.trans (fx.trans fy.symm))
    exact del (vy ▸ h')
  have hf : Part J Q f := by
    intro u hu v hv e'
    by_cases ux : u = x
    · subst u; exact sep' _ hv e'
    by_cases vx : v = x
    · subst v; exact Ne.symm (sep' _ hu e'.symm)
    exact fun eq => e'.ne (inj (Finset.mem_erase.mpr ⟨ux,hu⟩)
      (Finset.mem_erase.mpr ⟨vx,hv⟩) eq)
  have mf : ∀ i, mass Q f i = 1 + if a = i then 1 else 0 := by
    intro i
    have z := mass_insert (show x ∉ A by simp [A]) f i
    rw [rainbow_mass inj ca,fx,show insert x A = Q from Finset.insert_erase hx] at z
    exact z
  obtain ⟨g,hg,mg,_⟩ := glue (away _ _) hf hc
    (fun u hu v hv e => ((Finset.mem_sdiff.mp hv).2 (sep _ hu _ e)).elim)
  rw [sdiff_join (Finset.subset_univ Q)] at hg mg
  apply good_all.mp
  refine ⟨g,hg,fun i j => ?_⟩
  rw [mg,mg,mf,mf]
  have := szc i j
  dsimp only at this
  omega

variable [Fintype V] [DecidableRel G.Adj]

lemma ore_all (ho : HasOreDegreeLe G (2*r)) : Ore G Finset.univ r :=
  fun u _ v _ e => by rw [deg_all,deg_all]; exact ho u v e

lemma ore_subgraph [DecidableRel J.Adj] (le : J ≤ G) (ho : HasOreDegreeLe G (2*r)) :
    HasOreDegreeLe J (2*r) :=
  fun u v e => (Nat.add_le_add (degree_le_of_le (v := u) le)
    (degree_le_of_le (v := v) le)).trans (ho _ _ (le e))

lemma damaged_bi (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hr : 3 ≤ r)
    (ho : HasOreDegreeLe G (2*r)) (cf : G.CliqueFree (r+1))
    (fail : ¬ EquitablyColorableFin G r) (hb : Bi G r D)
    {x y : V} (hx : x ∈ D) (e : G.Adj x y) :
    EquitablyColorableFin (G.deleteEdges {s(x,y)}) r := by
  let J := G.deleteEdges {s(x,y)}
  have le : J ≤ G := G.deleteEdges_le _
  have cf' : J.CliqueFree (r+1) := fun Q h => cf Q (h.mono le)
  have sep := block_closed (by omega) (ore_all ho)
    (in_blocks.mpr ⟨Finset.subset_univ D,bi_bad (by omega) hb⟩)
  obtain ⟨_,⟨c,hc,eq⟩,_⟩ := remainder kk hr (ore_all ho) cf
    (fun h => fail (good_all.mp h)) (Finset.subset_univ D) hb
  have rest : Part J (Finset.univ \ D) c := fun _ h _ h' a => hc _ h _ h' (le a)
  have good : Good J D r := by
    by_contra hn
    have oj := ore_subgraph le ho
    obtain ⟨A,ad,bi,_⟩ := has_bi_of_fail kk hr
      (ore_sub (ore_all oj) (Finset.subset_univ D)) cf' hn
    have eq' := Finset.eq_of_subset_of_card_le ad ((bi_size hb).trans (bi_size bi).symm).le
    subst A
    let H := J.induce (D : Set V)
    let v : (D : Set V) := ⟨x,hx⟩
    obtain ⟨p,sat⟩ := bi_sat bi
    obtain ⟨u,a⟩ := (H.degree_pos_iff_exists_adj v).mp (p v)
    have tight := sat v u a
    rw [degree_induce_eq_degIn,degree_induce_eq_degIn] at tight
    have up := ho x u.val (le (show J.Adj x u.val from a))
    have low := (deg_le J D u.val).trans (degree_le_of_le le)
    have drop : J.degree x < G.degree x := by
      rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
      apply Finset.card_lt_card
      refine ⟨fun w hw => (G.mem_neighborFinset _ _).mpr (le ((J.mem_neighborFinset _ _).mp hw)),?_⟩
      intro a'
      have ex := (J.mem_neighborFinset _ _).mp (a' ((G.mem_neighborFinset _ _).mpr e))
      simp [J] at ex
    have l : degIn J D x < G.degree x := (deg_le _ _ _).trans_lt drop
    change degIn J D x + degIn J D u.val = 2*r at tight
    omega
  obtain ⟨f,hf,mf⟩ := good
  obtain ⟨g,hg,mg,_⟩ := glue (away _ _) hf rest
    (fun a ha v hv h => ((Finset.mem_sdiff.mp hv).2
      (sep a ha v (Finset.mem_univ _) (le h))).elim)
  rw [sdiff_join (Finset.subset_univ D)] at hg mg
  apply good_all.mp
  exact ⟨g,hg,fun i j => by rw [mg,mg,eq i j]; have := mf i j; omega⟩

def internal (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Fin r) :=
  G.edgeFinset.filter fun e => ∃ u v, e = s(u,v) ∧ f u = f v

local instance componentFintype (G : SimpleGraph V) : Fintype G.ConnectedComponent :=
  Fintype.ofFinite _

def family (G : SimpleGraph V) (r : ℕ) :=
  (@Finset.univ G.ConnectedComponent (Fintype.ofFinite _)).filter fun C =>
    Nonempty (G.induce C.supp ≃g completeGraph (Fin (r+1)))

def Picks (G : SimpleGraph V) (r : ℕ) (p : G.ConnectedComponent → Sym2 V) :=
  ∀ C ∈ family G r, ∃ u ∈ C.supp, ∃ v ∈ C.supp, G.Adj u v ∧ p C = s(u,v)

omit [DecidableRel G.Adj] in
lemma picks_inj {p : G.ConnectedComponent → Sym2 V} (h : Picks G r p) :
    Set.InjOn p (family G r : Set G.ConnectedComponent) := by
  intro C hc E he eq
  obtain ⟨u,hu,v,_,_,e⟩ := h C hc
  obtain ⟨a,ha,d,hd,_,e'⟩ := h E he
  rw [e,e',Sym2.eq_iff] at eq
  rcases eq with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ConnectedComponent.eq_of_common_vertex hu ha
  exact ConnectedComponent.eq_of_common_vertex hu hd

omit [DecidableRel G.Adj] in
lemma clique_collision (C : G.ConnectedComponent) (hc : C ∈ family G r) (f : V → Fin r) :
    ∃ u ∈ C.supp, ∃ v ∈ C.supp, G.Adj u v ∧ f u = f v := by
  have h : Nonempty (G.induce C.supp ≃g completeGraph (Fin (r+1))) :=
    (Finset.mem_filter.mp hc).2
  obtain ⟨sz,cl⟩ := complete_iff.mp h
  by_contra! hn
  have inj : Function.Injective (fun v : C.supp => f v.val) := by
    intro v w e
    by_contra ne
    exact hn _ v.property _ w.property (cl v w ne) e
  have := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,sz] at this
  omega

lemma collisions (f : V → Fin r) :
    ∃ p, Picks G r p ∧ (family G r).image p ⊆ internal G f := by
  have all : ∀ C : family G r, ∃ u ∈ C.val.supp, ∃ v ∈ C.val.supp, G.Adj u v ∧ f u = f v :=
    fun C => clique_collision _ C.property f
  choose a ha b hb pair using all
  let p := fun C => if h : C ∈ family G r then s(a ⟨C,h⟩,b ⟨C,h⟩) else s(C.out,C.out)
  refine ⟨p,fun C hC => ⟨_,ha ⟨C,hC⟩,_,hb ⟨C,hC⟩,(pair _).1,by simp [p,hC]⟩,?_⟩
  intro y hy
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hy
  have eq : p C = s(a ⟨C,hC⟩,b ⟨C,hC⟩) := by simp [p,hC]
  exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (eq.symm ▸ (show
    s(a ⟨C,hC⟩,b ⟨C,hC⟩) ∈ G.edgeSet from (pair _).1)),_,_,eq,(pair _).2⟩

lemma internal_nonempty (fail : ¬ EquitablyColorableFin G r)
    {f : V → Fin r} (h : Balanced (mass Finset.univ f)) : (internal G f).Nonempty := by
  by_contra hn
  apply fail
  exact ⟨f,fun v w e he => hn ⟨s(v,w),
    Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr e,v,w,rfl,he⟩⟩,h⟩

lemma after_deletion (A : Finset (Sym2 V))
    (good : EquitablyColorableFin (G.deleteEdges (A : Set (Sym2 V))) r) :
    ∃ f : V → Fin r, Balanced (mass Finset.univ f) ∧ internal G f ⊆ A := by
  obtain ⟨f,hf,sz⟩ := good
  refine ⟨f,sz,?_⟩
  intro e h
  obtain ⟨he,⟨u,v,rfl,eq⟩⟩ := Finset.mem_filter.mp h
  by_contra hn
  exact hf u v (deleteEdges_adj.mpr ⟨mem_edgeFinset.mp he,hn⟩) eq

lemma count_internal (f : V → Fin r) :
    (family G r).card ≤ (internal G f).card := by
  obtain ⟨p,hp,sub⟩ := collisions (G := G) f
  have := Finset.card_le_card sub
  rwa [Finset.card_image_of_injOn (picks_inj hp)] at this

lemma prescribe_cliques (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u})
    (hr : 3 ≤ r) (ho : HasOreDegreeLe G (2*r)) (pos : 0 < (family G r).card)
    (p : G.ConnectedComponent → Sym2 V) (pick : Picks G r p) :
    ∃ f : V → Fin r, Balanced (mass Finset.univ f) ∧ internal G f = (family G r).image p := by
  let A := (family G r).image p
  let J := G.deleteEdges (A : Set (Sym2 V))
  have le : J ≤ G := G.deleteEdges_le _
  have cf : J.CliqueFree (r+1) := by
    intro Q hq
    have orig := hq.mono le
    have mem : Q ∈ blocks G Finset.univ r := in_blocks.mpr ⟨Finset.subset_univ _,clique_bad orig⟩
    obtain ⟨C,hC⟩ := component_of_closed (clique_bad orig).1
      (fun v hv y => block_closed (by omega) (ore_all ho) mem v hv y (Finset.mem_univ _))
    have hc : C ∈ family G r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [hC]; exact clique_iff.mpr orig⟩
    obtain ⟨a,ha,b,hb,e,eq⟩ := pick C hc
    rw [hC] at ha hb
    have edge := hq.isClique ha hb e.ne
    exact (deleteEdges_adj.mp edge).2 (Finset.mem_image.mpr ⟨C,hc,eq⟩)
  obtain ⟨C,hC⟩ := Finset.card_pos.mp pos
  obtain ⟨x,hx,y,hy,e,eq⟩ := pick C hC
  let Q := C.supp.toFinset
  have hq : (Q : Set V) = C.supp := Set.coe_toFinset _
  have sz : Q.card = r+1 := by
    obtain ⟨iso⟩ := (Finset.mem_filter.mp hC).2
    exact (part_of_iso iso hq).card_eq
  have sep : ∀ a ∈ Q, ∀ b, J.Adj a b → b ∈ Q := by
    intro a ha b ab
    exact Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp ha) (le ab))
  have del : ¬ J.Adj x y := fun edge => (deleteEdges_adj.mp edge).2
    (Finset.mem_image.mpr ⟨C,hC,eq⟩)
  have good := damaged_clique hr sz sep (Set.mem_toFinset.mpr hx) (Set.mem_toFinset.mpr hy)
    e.ne del (good_or_near kk hr (ore_sub (ore_all (ore_subgraph le ho)) Finset.sdiff_subset) cf)
  obtain ⟨f,hf,sub⟩ := after_deletion (G := G) A good
  exact ⟨f,hf,Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_le.trans (count_internal f))⟩

omit [DecidableRel G.Adj] in
lemma family_empty (zero : (family G r).card = 0) :
    ∀ C : G.ConnectedComponent, ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin (r+1))) := by
  intro C h
  have pos : 0 < (family G r).card :=
    Finset.card_pos.mpr ⟨C,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  omega

lemma prescribe_bi (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u})
    (hr : 3 ≤ r) (ho : HasOreDegreeLe G (2*r)) (fail : ¬ EquitablyColorableFin G r)
    (zero : (family G r).card = 0)
    (H : G.ConnectedComponent) (hb : IsExceptionalBicliqueAt r (G.induce H.supp))
    (x : V) (hx : x ∈ H.supp) (y : V) (_hy : y ∈ H.supp) (e : G.Adj x y) :
    ∃ f : V → Fin r, Balanced (mass Finset.univ f) ∧ internal G f = {s(x,y)} := by
  have cf := no_component_clique (by omega) ho (family_empty zero)
  have hi : Bi G r H.supp.toFinset := by unfold Bi; rw [Set.coe_toFinset]; exact hb
  have good := damaged_bi kk hr ho cf fail hi (Set.mem_toFinset.mpr hx) e
  obtain ⟨f,hf,sub⟩ := after_deletion (G := G) (r := r) {s(x,y)} (by simpa using good)
  have := Finset.card_pos.mpr (internal_nonempty fail hf)
  exact ⟨f,hf,Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_singleton]; omega)⟩

theorem prescribe (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.prescribed_monochromatic_edges.{u} := by
  intro V _ G _ r hr ho fail
  refine ⟨prescribe_cliques kk hr ho,prescribe_bi kk hr ho fail,?_,?_⟩
  · by_cases pos : 0 < (family G r).card
    · obtain ⟨p,hp,_⟩ := collisions (G := G) (fun _ => (⟨0,by omega⟩ : Fin r))
      obtain ⟨f,hf,eq⟩ := prescribe_cliques kk hr ho pos p hp
      refine ⟨f,hf,?_⟩
      change (internal G f).card = max 1 (family G r).card
      rw [eq,Finset.card_image_of_injOn (picks_inj hp),max_eq_right pos]
    have zero : (family G r).card = 0 := by omega
    obtain ⟨H,hb⟩ : ∃ H : G.ConnectedComponent, IsExceptionalBicliqueAt r (G.induce H.supp) := by
      by_contra hn
      exact fail (kk G hr ho (family_empty zero) (fun C m hm hl hu e => hn ⟨C,m,hm,hl,hu,e⟩))
    obtain ⟨x,hx⟩ := H.nonempty_supp
    obtain ⟨v,e⟩ := ((G.induce H.supp).degree_pos_iff_exists_adj ⟨x,hx⟩).mp
      ((bi_sat hb).1 _)
    obtain ⟨f,hf,eq⟩ := prescribe_bi kk hr ho fail zero H hb x hx v.val v.property e
    refine ⟨f,hf,?_⟩
    change (internal G f).card = max 1 (family G r).card
    rw [eq,Finset.card_singleton,zero,max_eq_left (Nat.zero_le 1)]
  exact fun f hf => max_le (Finset.card_pos.mpr (internal_nonempty fail hf)) (count_internal f)

end
end KKOre.Full
