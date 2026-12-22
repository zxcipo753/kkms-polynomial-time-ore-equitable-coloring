module

public import KKOre.Parity

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section

set_option maxHeartbeats 2200000

universe u
variable {V : Type u} {W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}
  {S T U D : Finset V} {r b k : ℕ}

def Exceptional (G : SimpleGraph V) (b : ℕ) :=
  Nonempty (G ≃g completeGraph (Fin (b+1))) ∨
  (2 ≤ b ∧ IsExceptionalBicliqueAt b G) ∨ (b = 2 ∧ ¬ G.Colorable 2)

lemma transfer (e : G ≃g J) (h : Exceptional G b) : Exceptional J b := by
  rcases h with h1 | ⟨hb,a,ho,hl,hu,⟨f⟩⟩ | ⟨hb,hn⟩
  · obtain ⟨f⟩ := h1
    exact Or.inl ⟨e.symm.trans f⟩
  · exact Or.inr (Or.inl ⟨hb,a,ho,hl,hu,⟨e.symm.trans f⟩⟩)
  exact Or.inr (Or.inr ⟨hb,fun h' => hn (h'.of_hom e.toHom)⟩)

lemma conn_iso (e : G ≃g J) (h : G.Connected) : J.Connected := by
  obtain ⟨v⟩ := h.nonempty
  refine { preconnected := ?_, nonempty := ⟨e v⟩ }
  intro a b'
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b'
  exact (h x y).map e.toHom

lemma complete_iff [Fintype V] :
    Nonempty (G ≃g completeGraph (Fin k)) ↔
    Fintype.card V = k ∧ ∀ v w : V, v ≠ w → G.Adj v w := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(Fintype.card_congr e.toEquiv).trans (Fintype.card_fin _),
      fun v w h => e.map_rel_iff.mp (e.injective.ne h)⟩
  rintro ⟨hc,ha⟩
  let e := Fintype.equivFinOfCardEq hc
  exact ⟨{ toEquiv := e
           map_rel_iff' := fun {x y} => ⟨fun h => ha x y (fun z => h (congrArg e z)),
             fun h => e.injective.ne h.ne⟩ }⟩

lemma clique_iff :
    Nonempty (G.induce (S : Set V) ≃g completeGraph (Fin k)) ↔ G.IsNClique k S := by
  rw [complete_iff, show Fintype.card (S : Set V) = S.card by convert Fintype.card_coe S]
  exact ⟨fun h => ⟨fun _ hx _ hy e => h.2 ⟨_,hx⟩ ⟨_,hy⟩ (fun a => e (congrArg Subtype.val a)),h.1⟩,
    fun h => ⟨h.card_eq,fun x y e => h.isClique x.property y.property (fun a => e (Subtype.ext a))⟩⟩

lemma reach_closed {P : V → Prop} (cl : ∀ x y, P x → G.Adj x y → P y)
    {x y : V} (hx : P x) (h : G.Reachable x y) : P y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ e ih => exact cl _ _ ih e

lemma component_of_closed (con : (G.induce (D : Set V)).Connected)
    (cl : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D) :
    ∃ C : G.ConnectedComponent, C.supp = (D : Set V) := by
  obtain ⟨v⟩ := con.nonempty
  refine ⟨G.connectedComponentMk v.val,Set.ext (fun w => ?_)⟩
  rw [ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
  exact ⟨fun h => reach_closed (P := (· ∈ D)) (fun x y hx => cl x hx y) v.property h.symm,
    fun hw => (con ⟨w,hw⟩ v).map (@Embedding.induce V G (D : Set V)).toHom⟩

def componentSet (G : SimpleGraph V) (S : Finset V)
    (C : (G.induce (S : Set V)).ConnectedComponent) : Finset V :=
  S.filter fun v => ∃ hv : v ∈ S, (⟨v,hv⟩ : (S : Set V)) ∈ C.supp

lemma component_sub (C : (G.induce (S : Set V)).ConnectedComponent) :
    componentSet G S C ⊆ S := Finset.filter_subset _ _

lemma component_mem (C : (G.induce (S : Set V)).ConnectedComponent) (x : (S : Set V)) :
    x.val ∈ componentSet G S C ↔ x ∈ C.supp :=
  ⟨fun h => (Finset.mem_filter.mp h).2.choose_spec,fun h =>
    Finset.mem_filter.mpr ⟨x.property,x.property,h⟩⟩

def componentIso (C : (G.induce (S : Set V)).ConnectedComponent) :
    G.induce (componentSet G S C : Set V) ≃g (G.induce (S : Set V)).induce C.supp where
  toFun x := ⟨⟨x.val,component_sub C x.property⟩,
    (component_mem C ⟨x.val,component_sub C x.property⟩).mp x.property⟩
  invFun x := ⟨x.val.val,(component_mem C x.val).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def Bad (G : SimpleGraph V) (b : ℕ) (D : Finset V) :=
  (G.induce (D : Set V)).Connected ∧ Exceptional (G.induce (D : Set V)) b

def blocks (G : SimpleGraph V) (S : Finset V) (b : ℕ) :=
  S.powerset.filter (Bad G b)

lemma in_blocks : D ∈ blocks G S b ↔ D ⊆ S ∧ Bad G b D := by
  simp [blocks]

lemma component_bad (C : (G.induce (S : Set V)).ConnectedComponent)
    (ex : Exceptional ((G.induce (S : Set V)).induce C.supp) b) :
    componentSet G S C ∈ blocks G S b := by
  let e := (componentIso C).symm
  exact in_blocks.mpr ⟨component_sub C,
    conn_iso e C.maximal_connected_induce_supp.1,transfer e ex⟩

lemma clique_bad (h : G.IsNClique (b+1) D) : Bad G b D := by
  obtain ⟨e⟩ := clique_iff.mpr h
  exact ⟨conn_iso e.symm (completeGraph_connected_of_pos (by omega)),Or.inl ⟨e⟩⟩

lemma bad_nonempty (h : Bad G b D) : D.Nonempty := by
  obtain ⟨v⟩ := h.1.nonempty
  exact ⟨v.val,v.property⟩

section Degree
variable [Fintype V] [DecidableRel G.Adj]

lemma greedy (hk : 0 < k) (low : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, degIn G T x < k) :
    ∃ c : V → Fin k, Part G S c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx,hd⟩ := low S (by exact fun _ h => h) hn
      obtain ⟨c,hc⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
        (fun T ht => low T (ht.trans (Finset.erase_subset _ _)))
      obtain ⟨i,hi⟩ : ∃ i : Fin k, i ∉ (N_in G S x).image c := by
        by_contra! hh
        have z := (Finset.card_le_card (show Finset.univ ⊆ (N_in G S x).image c from
          fun i _ => hh i)).trans Finset.card_image_le
        rw [Finset.card_univ,Fintype.card_fin] at z
        exact (not_le.mpr hd) z
      let f := fun y => if y = x then i else c y
      have hx' : ∀ y ∈ S, G.Adj x y → f x ≠ f y := by
        intro y hy e
        unfold f
        rw [ite_eq_left rfl,ite_eq_right (Ne.symm e.ne)]
        exact fun h => hi (Finset.mem_image.mpr ⟨y,adj_in.mpr ⟨e,hy⟩,h.symm⟩)
      refine ⟨f,fun u hu v hv e => ?_⟩
      by_cases ux : u = x
      · subst u; exact hx' v hv e
      by_cases vx : v = x
      · subst v; exact Ne.symm (hx' u hu e.symm)
      simpa [f,ux,vx] using hc _ (Finset.mem_erase.mpr ⟨ux,hu⟩) _ (Finset.mem_erase.mpr ⟨vx,hv⟩) e
    exact ⟨fun _ => ⟨0,hk⟩,fun u hu => (hn ⟨u,hu⟩).elim⟩

lemma ore_greedy (ho : Ore G S b) : ∃ c : V → Fin (b+1), Part G S c := by
  apply greedy (by omega)
  intro T sub hn
  by_contra! h
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (N_in G T x).card from
    lt_of_lt_of_le (by omega) (h x hx))
  obtain ⟨e,ht⟩ := adj_in.mp hy
  have := ore_sub ho sub x hx y ht e
  have := h x hx
  have := h y ht
  omega

lemma sat_closed (ho : Ore G S b) (sub : T ⊆ S)
    (high : ∀ x ∈ T, b ≤ degIn G T x) (hb : 0 < b) :
    (∀ x ∈ T, degIn G T x = b) ∧
    (∀ x ∈ T, ∀ y ∈ S, G.Adj x y → y ∈ T) := by
  have lim : ∀ x ∈ T, degIn G S x ≤ b := by
    intro x hx
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (N_in G T x).card from hb.trans_le (high x hx))
    obtain ⟨e,ht⟩ := adj_in.mp hz
    have := ho x (sub hx) z (sub ht) e
    have := (high z ht).trans (deg_mono sub z)
    omega
  refine ⟨fun x hx => le_antisymm ((deg_mono sub x).trans (lim x hx)) (high x hx),?_⟩
  intro x hx y hy e
  have eq : N_in G T x = N_in G S x := Finset.eq_of_subset_of_card_le
    (fun _ h => adj_in.mpr ⟨(adj_in.mp h).1,sub (adj_in.mp h).2⟩)
    ((lim x hx).trans (high x hx))
  have h : y ∈ N_in G T x := by rw [eq]; exact adj_in.mpr ⟨e,hy⟩
  exact (adj_in.mp h).2

lemma critical_two (ho : HasOreDegreeLe G 4) (con : G.Connected) (hn : ¬ G.Colorable 2) :
    (∀ x, G.degree x = 2) ∧ (Fintype.card V = 3 ∨ 5 ≤ Fintype.card V) := by
  have hex : ∃ T : Finset V, T.Nonempty ∧ ∀ x ∈ T, 2 ≤ degIn G T x := by
    by_contra! he
    obtain ⟨c,hc⟩ := greedy (G := G) (S := Finset.univ) (k := 2) (by omega)
      (fun T _ ht => he T ht)
    exact hn ⟨Coloring.mk c (fun {x y} e => hc _ (Finset.mem_univ _) _ (Finset.mem_univ _) e)⟩
  obtain ⟨T,⟨x,hx⟩,high⟩ := hex
  have ha : Ore G Finset.univ 2 := fun u _ v _ e => by rw [deg_all,deg_all]; exact ho u v e
  obtain ⟨hd,cl⟩ := sat_closed ha (Finset.subset_univ T) high (by omega)
  have all : ∀ v, v ∈ T := fun v => reach_closed (P := (· ∈ T))
    (fun a z h => cl a h z (Finset.mem_univ z)) hx (con x v)
  have reg : ∀ v, G.degree v = 2 := by
    intro v
    have eq := hd v (all v)
    rw [Finset.eq_univ_of_forall all,deg_all] at eq
    exact eq
  refine ⟨reg,?_⟩
  have := G.degree_lt_card_verts x
  have := reg x
  by_contra! h
  have four : Fintype.card V = 4 := by omega
  let A := G.neighborFinset x
  let B := Aᶜ
  have ca : A.card = 2 := reg x
  have cb : B.card = 2 := by rw [Finset.card_compl,ca,four]
  have xb : x ∈ B := Finset.mem_compl.mpr (G.notMem_neighborFinset_self _)
  have cross : ∀ v ∈ B, G.neighborFinset v = A := by
    intro v hv
    apply Finset.eq_of_subset_of_card_le _ (by apply le_of_eq; rw [ca,card_neighborFinset_eq_degree,reg])
    intro w hw
    by_contra nw
    have wb : w ∈ B := Finset.mem_compl.mpr nw
    have e := (G.mem_neighborFinset v w).mp hw
    have vx : v ≠ x := by rintro rfl; exact nw hw
    have wx : w ≠ x := fun eq => (Finset.mem_compl.mp hv)
      ((G.mem_neighborFinset x v).mpr (eq ▸ e.symm))
    have sub : ({x,v,w} : Finset V) ⊆ B := by simp [Finset.insert_subset_iff,xb,hv,wb]
    have lt := Finset.card_le_card sub
    rw [cb,Finset.card_triple_eq_three_iff.mpr ⟨Ne.symm vx,Ne.symm wx,e.ne⟩] at lt
    omega
  have rev : ∀ v ∈ A, G.neighborFinset v = B := by
    intro v hv
    symm
    apply Finset.eq_of_subset_of_card_le _ (by apply le_of_eq; rw [cb,card_neighborFinset_eq_degree,reg])
    intro w hw
    exact (G.mem_neighborFinset v w).mpr ((G.mem_neighborFinset w v).mp
      (by rw [cross w hw]; exact hv)).symm
  apply hn
  refine ⟨Coloring.mk (fun v => if v ∈ A then (0 : Fin 2) else 1) ?_⟩
  intro u v e
  have hmem := (G.mem_neighborFinset u v).mpr e
  by_cases hu : u ∈ A
  · rw [rev u hu] at hmem
    have hv := Finset.mem_compl.mp hmem
    simp [hu,hv]
  rw [cross u (Finset.mem_compl.mpr hu)] at hmem
  simp [hu,hmem]

lemma bad_kind (_hb : 0 < b) (ho : Ore G S b) (hd : D ∈ blocks G S b) :
    G.IsNClique (b+1) D ∨
    (2 ≤ b ∧ IsExceptionalBicliqueAt b (G.induce (D : Set V))) ∨
    (b = 2 ∧ 5 ≤ D.card ∧ ∀ v ∈ D, degIn G D v = 2) := by
  obtain ⟨sub,con,ex⟩ := in_blocks.mp hd
  rcases ex with h | h | ⟨rfl,h⟩
  · exact Or.inl (clique_iff.mp h)
  · exact Or.inr (Or.inl h)
  obtain ⟨reg,sz⟩ := critical_two (ore_iff.mp (ore_sub ho sub)) con h
  rcases sz with sz | sz
  · left
    apply clique_iff.mp
    exact complete_iff.mpr ⟨sz,fun v _ hv => ((degree_eq_card_sub_one _ v).mp
      (by rw [reg,sz])) hv⟩
  rw [show Fintype.card (D : Set V) = D.card by convert Fintype.card_coe D] at sz
  exact Or.inr (Or.inr ⟨rfl,sz,fun v hv => by
    have := reg ⟨v,hv⟩
    rwa [degree_induce_eq_degIn] at this⟩)

lemma block_size (hb : 0 < b) (ho : Ore G S b) (hd : D ∈ blocks G S b) :
    b+1 ≤ D.card := by
  rcases bad_kind hb ho hd with h | ⟨_,h⟩ | ⟨_,_,_⟩
  · exact h.card_eq.ge
  · have e := bi_card h
    rw [show Fintype.card (D : Set V) = D.card by convert Fintype.card_coe D] at e
    omega
  omega

lemma bi_sat (h : IsExceptionalBicliqueAt b G) :
    (∀ v, 0 < G.degree v) ∧ (∀ u v, G.Adj u v → G.degree u + G.degree v = 2*b) := by
  obtain ⟨m,_,hl,hu,⟨e⟩⟩ := h
  constructor
  · intro v
    rw [← e.degree_eq v]
    cases e v with
    | inl i => rw [degree_completeBipartiteGraph_inl]; omega
    | inr j => rw [degree_completeBipartiteGraph_inr]; omega
  intro u v h
  have a := e.map_adj_iff.mpr h
  rw [← e.degree_eq u,← e.degree_eq v]
  cases h₁ : e u <;> cases h₂ : e v <;> rw [h₁,h₂] at a
  · simp at a
  · rw [degree_completeBipartiteGraph_inl,degree_completeBipartiteGraph_inr]; omega
  · rw [degree_completeBipartiteGraph_inr,degree_completeBipartiteGraph_inl]; omega
  · simp at a

lemma block_closed (hb : 0 < b) (ho : Ore G S b) (hd : D ∈ blocks G S b) :
    ∀ x ∈ D, ∀ y ∈ S, G.Adj x y → y ∈ D := by
  have sub := (in_blocks.mp hd).1
  rcases bad_kind hb ho hd with h | ⟨_,h⟩ | ⟨rfl,_,reg⟩
  · exact (sat_closed ho sub (fun x hx => by
      have := deg_clique (G := G) h.isClique hx
      have := h.card_eq
      omega) hb).2
  · let e : G.induce (D : Set V) →g G.induce (S : Set V) :=
      { toFun := fun v => ⟨v.val,sub v.property⟩
        map_rel' := fun a => a }
    have he : Function.Injective e := fun x y a =>
      Subtype.ext (show x.val = y.val from congrArg (fun z : (S : Set V) => z.val) a)
    obtain ⟨C,hC,_⟩ := saturated_subgraph_is_component (ore_iff.mp ho)
      (in_blocks.mp hd).2.1 (bi_sat h).1 (bi_sat h).2 e he
    intro x hx y hy a
    have xx : e ⟨x,hx⟩ ∈ C.supp := by rw [hC]; exact ⟨_,rfl⟩
    have yy := C.mem_supp_of_adj_mem_supp xx (show
      (G.induce (S : Set V)).Adj (e ⟨x,hx⟩) ⟨y,hy⟩ from a)
    rw [hC] at yy
    obtain ⟨w,hw⟩ := yy
    exact (show w.val = y from congrArg Subtype.val hw) ▸ w.property
  exact (sat_closed ho sub (fun x hx => (reg x hx).ge) hb).2

lemma block_as_component (hb : 0 < b) (ho : Ore G S b) (hd : D ∈ blocks G S b) :
    ∃ C : (G.induce (S : Set V)).ConnectedComponent, componentSet G S C = D := by
  have sub := (in_blocks.mp hd).1
  obtain ⟨x,hx⟩ := bad_nonempty (in_blocks.mp hd).2
  let a : (S : Set V) := ⟨x,sub hx⟩
  let f : G.induce (D : Set V) →g G.induce (S : Set V) :=
    { toFun := fun y => ⟨y.val,sub y.property⟩
      map_rel' := fun h => h }
  refine ⟨(G.induce (S : Set V)).connectedComponentMk a,?_⟩
  ext y
  by_cases hy : y ∈ S
  · rw [component_mem (G := G) (S := S) ((G.induce (S : Set V)).connectedComponentMk a) ⟨y,hy⟩,ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq]
    exact ⟨fun h => reach_closed (P := fun v : (S : Set V) => v.val ∈ D)
      (fun u v hu => block_closed hb ho hd _ hu _ v.property) hx h.symm,
      fun h => ((in_blocks.mp hd).2.1 ⟨y,h⟩ ⟨x,hx⟩).map f⟩
  exact iff_of_false (fun h => hy (component_sub _ h)) (fun h => hy (sub h))

lemma blocks_disjoint (hb : 0 < b) (ho : Ore G S b) :
    (blocks G S b : Set (Finset V)).PairwiseDisjoint id := by
  intro A ha B hB hn
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨C,rfl⟩ := block_as_component hb ho ha
  obtain ⟨E,rfl⟩ := block_as_component hb ho hB
  have hs := component_sub C hx
  have he := ConnectedComponent.eq_of_common_vertex
    ((component_mem C ⟨x,hs⟩).mp hx) ((component_mem E ⟨x,hs⟩).mp hy)
  exact hn (congrArg (componentSet G S) he)

lemma blocks_bound (hb : 0 < b) (ho : Ore G S b) (F : Finset (Finset V))
    (sub : F ⊆ blocks G S b) (inU : ∀ D ∈ F, D ⊆ U) (sz : ∀ D ∈ F, k ≤ D.card) :
    F.card * k ≤ U.card := by
  have dis : (F : Set (Finset V)).PairwiseDisjoint id :=
    fun _ ha _ hz => blocks_disjoint hb ho (sub ha) (sub hz)
  calc
    _ = ∑ _D ∈ F, k := by simp
    _ ≤ ∑ D ∈ F, D.card := Finset.sum_le_sum sz
    _ = (F.biUnion id).card := (Finset.card_biUnion dis).symm
    _ ≤ _ := Finset.card_le_card fun _ h => by
      obtain ⟨D,hd,hm⟩ := Finset.mem_biUnion.mp h
      exact inU D hd hm

lemma count_blocks (hb : 0 < b) (ho : Ore G S b) :
    (blocks G S b).card * (b+1) ≤ S.card :=
  blocks_bound hb ho _ (fun _ h => h) (fun _ h => (in_blocks.mp h).1)
    (fun _ => block_size hb ho)

end Degree

section Clean
variable [Fintype V] [DecidableRel G.Adj]

lemma clean (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hb : 0 < b)
    (ho : Ore G S b) (none : ∀ D, D ∉ blocks G S b) : Good G S b := by
  have no : ∀ C : (G.induce (S : Set V)).ConnectedComponent,
      ¬ Exceptional ((G.induce (S : Set V)).induce C.supp) b :=
    fun C h => none _ (component_bad C h)
  by_cases h1 : b = 1
  · subst b
    refine ⟨fun _ => 0,?_,fun i j => by rw [Subsingleton.elim i j]; omega⟩
    intro x hx y hy e
    have h : G.IsNClique (1+1) {x,y} := by
      refine ⟨?_,by simp [e.ne]⟩
      intro a ha z hz ne
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha hz
      rcases ha with rfl|rfl <;> rcases hz with rfl|rfl
      · exact (ne rfl).elim
      · exact e
      · exact e.symm
      · exact (ne rfl).elim
    exact (none _ (in_blocks.mpr ⟨by simp [Finset.insert_subset_iff,hx,hy],clique_bad h⟩)).elim
  apply (good_iff hb).mpr
  by_cases h2 : b = 2
  · subst b
    refine equitable_two_of_bipartite_ore4_clean _ ?_ (ore_iff.mp ho)
      (fun C h => no C (Or.inr (Or.inl ⟨le_rfl,h⟩)))
    apply colorable_iff_forall_connectedComponent.mpr
    intro C
    by_contra hn
    exact no C (Or.inr (Or.inr ⟨rfl,hn⟩))
  exact kk _ (by omega) (ore_iff.mp ho) (fun C h => no C (Or.inl h))
    (fun C m hm hl hu e => no C (Or.inr (Or.inl ⟨by omega,m,hm,hl,hu,e⟩)))

lemma clean_after (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hb : 0 < b)
    (ho : Ore G S b) (hit : ∀ D ∈ blocks G S b, ∃ v ∈ D, v ∈ T) :
    Good G (S \ T) b := by
  apply clean kk hb (ore_sub ho (Finset.sdiff_subset))
  intro D hd
  obtain ⟨sub,bad⟩ := in_blocks.mp hd
  obtain ⟨v,hv,ht⟩ := hit D (in_blocks.mpr ⟨sub.trans Finset.sdiff_subset,bad⟩)
  exact (Finset.mem_sdiff.mp (sub hv)).2 ht

end Clean

def MaxInd (G : SimpleGraph V) (S I : Finset V) :=
  I ⊆ S ∧ Independent G I ∧ ∀ J ⊆ S, Independent G J → J.card ≤ I.card

lemma max_ind (G : SimpleGraph V) (S : Finset V) : ∃ I, MaxInd G S I := by
  let F := S.powerset.filter (Independent G)
  have h : ∅ ∈ F := by simp [F,Independent]
  obtain ⟨I,hi,hm⟩ := Finset.exists_max_image F Finset.card ⟨_,h⟩
  obtain ⟨sub,ind⟩ := Finset.mem_filter.mp hi
  exact ⟨I,Finset.mem_powerset.mp sub,ind,fun J hj hn =>
    hm J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hj,hn⟩)⟩

lemma max_ind_size {I : Finset V} (hi : MaxInd G S I) {f : V → Fin k}
    (hp : Part G S f) : S.card ≤ k * I.card := by
  rw [← mass_sum S f]
  calc
    _ ≤ ∑ _i : Fin k, I.card := Finset.sum_le_sum fun i _ =>
      hi.2.2 _ (Finset.filter_subset (fun v => f v = i) S) (by
        intro x hx y hy e
        obtain ⟨hx',ex⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy',ey⟩ := Finset.mem_filter.mp hy
        exact hp _ hx' _ hy' e (ex.trans ey.symm))
    _ = _ := by simp

lemma dominates {I : Finset V} (hi : MaxInd G S I) {x : V} (hx : x ∈ S) :
    ∃ y ∈ I, x = y ∨ G.Adj x y := by
  by_contra! h
  have hn : x ∉ I := fun h' => (h _ h').1 rfl
  have h' : Independent G (insert x I) := by
    intro a ha z hz e
    rcases Finset.mem_insert.mp ha with rfl|ha' <;> rcases Finset.mem_insert.mp hz with rfl|hz'
    · exact e.ne rfl
    · exact (h _ hz').2 e
    · exact (h _ ha').2 e.symm
    exact hi.2.1 _ ha' _ hz' e
  have := hi.2.2 _ (Finset.insert_subset hx hi.1) h'
  rw [Finset.card_insert_of_notMem hn] at this
  omega

lemma representatives {ι : Type*} (A : Finset ι) (I : Finset V) (P : ι → V → Prop)
    (h : ∀ i ∈ A, ∃ v ∈ I, P i v) :
    ∃ L ⊆ I, L.card ≤ A.card ∧ ∀ i ∈ A, ∃ v ∈ L, P i v := by
  have pick : ∀ i : A, ∃ v ∈ I, P i.val v := fun i => h _ i.property
  choose f hf hp using pick
  refine ⟨Finset.univ.image f,?_,Finset.card_image_le.trans (by simp),?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact hf i
  exact fun i hi => ⟨_,Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩,hp ⟨i,hi⟩⟩

lemma trim {I : Finset V} {F : Finset (Finset V)} (sz : F.card ≤ k) (hk : k ≤ I.card)
    (h : ∀ D ∈ F, ∃ v ∈ I, v ∈ D) :
    ∃ T ⊆ I, T.card = k ∧ ∀ D ∈ F, ∃ v ∈ D, v ∈ T := by
  obtain ⟨L,hl,sl,hm⟩ := representatives F I (fun D v => v ∈ D) h
  obtain ⟨T,ht,ti,st⟩ := Finset.exists_subsuperset_card_eq hl (sl.trans sz) hk
  refine ⟨T,ti,st,fun D hd => ?_⟩
  obtain ⟨v,hv,vd⟩ := hm D hd
  exact ⟨v,vd,ht hv⟩

end
end KKOre.Full
