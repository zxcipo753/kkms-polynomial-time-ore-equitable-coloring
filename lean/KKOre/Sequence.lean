module

public import KKOre.Allocation

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section

set_option maxHeartbeats 2200000
universe u
variable {V : Type u} {G : SimpleGraph V} {r b t : ℕ}
  {S Z D T : Finset V}

lemma bi_side [Fintype V] [DecidableRel G.Adj] (hb : IsExceptionalBicliqueAt b G) :
    (∀ v, G.degree v = b) ∨
    ∃ A : Finset V, 0 < A.card ∧ A.card < b ∧ ∀ v ∈ A, A.card + G.degree v = 2*b := by
  obtain ⟨m,_,lo,hi,⟨e⟩⟩ := hb
  rcases lt_trichotomy m b with h|h|h
  · let f := fun i : Fin m => e.symm (.inl i)
    have hf : Function.Injective f := fun _ _ he => Sum.inl.inj (e.symm.injective he)
    have sz : (Finset.univ.image f).card = m := by
      rw [Finset.card_image_of_injective _ hf]; simp
    right
    refine ⟨Finset.univ.image f,by omega,by omega,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [sz]
    change m + G.degree (e.symm (.inl i)) = _
    rw [e.symm.degree_eq (.inl i),degree_completeBipartiteGraph_inl]
    omega
  · left
    intro v
    rw [← e.degree_eq v]
    cases e v with
    | inl => rw [degree_completeBipartiteGraph_inl]; omega
    | inr => rw [degree_completeBipartiteGraph_inr]; omega
  let f := fun j : Fin (2*b-m) => e.symm (.inr j)
  have hf : Function.Injective f := fun _ _ he => Sum.inr.inj (e.symm.injective he)
  have sz : (Finset.univ.image f).card = 2*b-m := by
    rw [Finset.card_image_of_injective _ hf]; simp
  right
  refine ⟨Finset.univ.image f,by omega,by omega,?_⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  rw [sz]
  change 2*b-m + G.degree (e.symm (.inr j)) = _
  rw [e.symm.degree_eq (.inr j),degree_completeBipartiteGraph_inr]
  omega

variable [Fintype V] [DecidableRel G.Adj]

def DS (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :=
  (∀ i : ℕ, 1 ≤ i → i < r → (Finset.univ.filter fun v => 2*r-i ≤ G.degree v).card < i) ∧
    (Finset.univ.filter fun v => r ≤ G.degree v).card ≤ r

-- Index i in Fin n denotes the (i.val + 1)-st largest degree.
lemma ranked_degree {e : Fin (Fintype.card V) ≃ V}
    (order : Antitone (fun i => G.degree (e i))) (i : Fin (Fintype.card V)) (a : ℕ) :
    G.degree (e i) < a ↔ (Finset.univ.filter fun v => a ≤ G.degree v).card ≤ i.val := by
  have size : (Finset.univ.filter fun j => a ≤ G.degree (e j)).card =
      (Finset.univ.filter fun v => a ≤ G.degree v).card := by
    refine Finset.card_bij (fun j _ => e j)
      (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩)
      (fun _ _ _ _ h => e.injective h) ?_
    intro v hv
    obtain ⟨j,rfl⟩ := e.surjective v
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩,rfl⟩
  have cut := Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := i) (a := a) order
  rw [size] at cut
  constructor
  · exact fun h => le_of_not_gt (fun q => h.not_ge (cut.mp q))
  exact fun h => lt_of_not_ge (fun q => h.not_gt (cut.mpr q))

lemma ds_iff_sorted (hn : r < Fintype.card V) :
    DS G r ↔ (∃ e : Fin (Fintype.card V) ≃ V, Antitone (fun i => G.degree (e i)) ∧
      (∀ i : Fin (Fintype.card V), i.val + 1 < r → G.degree (e i) < 2 * r - (i.val + 1)) ∧
      (∀ i : Fin (Fintype.card V), i.val = r → G.degree (e i) < r)) := by
  constructor
  · intro ds
    let f := (Fintype.equivFin V).symm
    let d := fun i => OrderDual.toDual (G.degree (f i))
    let e := (Tuple.sort d).trans f
    have order : Antitone (fun i => G.degree (e i)) := fun _ _ h => Tuple.monotone_sort d h
    refine ⟨e,order,fun i hi => (ranked_degree order i _).mpr ?_,
      fun i hi => (ranked_degree order i _).mpr ?_⟩
    · exact Nat.le_of_lt_succ (ds.1 (i.val + 1) (by omega) hi)
    rw [hi]
    exact ds.2
  rintro ⟨e,order,top,last⟩
  refine ⟨fun j lo hi => ?_,(ranked_degree order ⟨r,hn⟩ _).mp (last _ rfl)⟩
  let i : Fin (Fintype.card V) := ⟨j-1,by omega⟩
  have eq : i.val+1 = j := by dsimp only [i]; omega
  have le := (ranked_degree order i _).mp (top i (by omega))
  rw [eq] at le
  omega

lemma high_count {k : ℕ} (h : ∀ x ∈ T, k ≤ G.degree x) :
    T.card ≤ (Finset.univ.filter fun v => k ≤ G.degree v).card :=
  Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h x hx⟩

lemma ds_bound (ds : DS G r) (hr : 3 ≤ r) (x : V) : G.degree x ≤ 2*r-2 := by
  have lt := ds.1 1 le_rfl (by omega)
  by_contra! h
  have le := high_count (G := G) (T := {x}) (k := 2*r-1) (by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    omega)
  rw [Finset.card_singleton] at le
  omega

lemma outside_bound (ds : DS G r) (sub : Z.card < r) (hc : G.IsClique (Z : Set V))
    {z : Fin t ↪ V} (hz : Finset.univ.image z = Z)
    (anti : Antitone (fun i => G.degree (z i))) (i : Fin t) :
    degIn G (Finset.univ \ Z) (z i) ≤ 2*(r-t) + (t-1-i.val) := by
  have sz : Z.card = t := by rw [← hz,Finset.card_image_of_injective _ z.injective]; simp
  have mem : z i ∈ Z := hz ▸ Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have := deg_clique (G := G) hc mem
  have sp := deg_split (G := G) (Finset.subset_univ Z) (z i)
  rw [deg_all] at sp
  have lt := ds.1 (i.val+1) (by omega) (by omega)
  by_contra! h
  have le := high_count (G := G) (T := (Finset.Iic i).image z) (k := 2*r-(i.val+1)) (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact le_trans (show 2 * r - (i.val + 1) ≤ G.degree (z i) by omega)
      (anti (Finset.mem_Iic.mp hj)))
  rw [Finset.card_image_of_injective _ z.injective,Fin.card_Iic] at le
  omega

lemma bi_side_on (hi : IsExceptionalBicliqueAt b (G.induce (D : Set V))) :
    (∀ v ∈ D, degIn G D v = b) ∨
    ∃ A ⊆ D, 0 < A.card ∧ A.card < b ∧ ∀ v ∈ A, A.card + degIn G D v = 2*b := by
  rcases bi_side hi with h | ⟨A,ha,hb,hd⟩
  · left
    intro v hv
    have := h ⟨v,hv⟩
    rwa [degree_induce_eq_degIn] at this
  let f : (D : Set V) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  right
  refine ⟨A.map f,?_,by rwa [Finset.card_map],by rwa [Finset.card_map],?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  intro v hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
  have h := hd y hy
  rw [degree_induce_eq_degIn] at h
  rw [Finset.card_map]
  exact h

lemma block_not_complete (ds : DS G r) (hb : 0 < b) (sum : Z.card+b = r)
    (hc : G.IsClique (Z : Set V)) (dis : Disjoint Z S) (ho : Ore G S b)
    (last : b = 2 → ∃ x ∈ Z, degIn G S x ≤ 2*b)
    (hd : D ∈ blocks G S b) (all : ∀ x ∈ Z, ∀ y ∈ D, G.Adj x y) : False := by
  have sub := (in_blocks.mp hd).1
  have dz := Disjoint.mono_right sub dis
  have zle : ∀ x ∈ Z, Z.card + D.card ≤ G.degree x + 1 := by
    intro x hx
    have dn : D ⊆ N_in G D x := fun _ h => adj_in.mpr ⟨all x hx _ h,h⟩
    have h : D.card ≤ degIn G D x := Finset.card_le_card dn
    have le := deg_mono (G := G) (Finset.subset_univ (Z ∪ D)) x
    rw [deg_all,degIn_union_disjoint G dz] at le
    have := deg_clique (G := G) hc hx
    omega
  have dle : ∀ y ∈ D, Z.card + degIn G D y ≤ G.degree y := by
    intro y hy
    have dn : Z ⊆ N_in G Z y := fun _ h => adj_in.mpr ⟨(all _ h y hy).symm,h⟩
    have h : Z.card ≤ degIn G Z y := Finset.card_le_card dn
    have le := deg_mono (G := G) (Finset.subset_univ (Z ∪ D)) y
    rw [deg_all,degIn_union_disjoint G dz] at le
    omega
  have regular : (∀ y ∈ D, degIn G D y = b) → False := by
    intro h
    have sz := block_size hb ho hd
    have high : ∀ v ∈ Z ∪ D, r ≤ G.degree v := by
      intro v hv
      rcases Finset.mem_union.mp hv with h'|h'
      · have := zle v h'; omega
      have := dle v h'
      rw [h v h'] at this
      omega
    have le := (high_count high).trans ds.2
    rw [Finset.card_union_of_disjoint dz] at le
    omega
  rcases bad_kind hb ho hd with h | ⟨_,h⟩ | ⟨rfl,sz,_⟩
  · exact regular (fun y hy => by
      have := deg_clique (G := G) h.isClique hy
      have := h.card_eq
      omega)
  · have sz := bi_card h
    rw [show Fintype.card (D : Set V) = D.card by convert Fintype.card_coe D] at sz
    rcases bi_side_on h with h'|⟨A,ad,ap,lt,ha⟩
    · exact regular h'
    have dza := Disjoint.mono_right ad dz
    have hi : ∀ v ∈ Z ∪ A, 2*r-(Z.card+A.card) ≤ G.degree v := by
      intro v hv
      rcases Finset.mem_union.mp hv with h'|h'
      · have := zle v h'; omega
      have := dle v (ad h')
      have := ha v h'
      omega
    have hle := high_count hi
    rw [Finset.card_union_of_disjoint dza] at hle
    exact (ds.1 _ (by omega) (by omega)).not_ge hle
  obtain ⟨x,hx,le⟩ := last rfl
  have h : D.card ≤ degIn G S x := Finset.card_le_card fun y hy => adj_in.mpr ⟨all _ hx _ hy,sub hy⟩
  omega

lemma ds_ore (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hr : 3 ≤ r)
    (ds : DS G r) (ho : Ore G S r) : Good G S r := by
  apply clean kk (by omega) ho
  intro D hd
  exact block_not_complete ds (by omega : 0 < r) (Z := ∅) (by simp)
    (by simp) (by simp) ho (by intro e; omega) hd (by simp)

theorem sequence (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.degree_sequence_clique_criterion.{u} := by
  rintro V _ G _ r hr hn order ⟨Z,lt,hc,ho⟩
  have ds : DS G r := (ds_iff_sorted (G := G) hn).mpr order
  let t := Z.card
  let S := Finset.univ \ Z
  let b := r-t
  have sum : t+b = r := by unfold b t; omega
  have hb : 0 < b := by unfold b t; omega
  have o : Ore G S b := ore_of_set (by ext; simp [S] : (S : Set V) = (Zᶜ : Set V)) ho
  by_cases hz : t = 0
  · have empty : Z = ∅ := Finset.card_eq_zero.mp hz
    have su : S = Finset.univ := by simp [S,empty]
    have br : b = r := by omega
    rw [su,br] at o
    exact good_all.mp (ds_ore kk hr ds o)
  let e : Fin t ≃ Z := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let d := fun i => OrderDual.toDual (G.degree (e i).val)
  let z : Fin t ↪ V := (Tuple.sort d).toEmbedding.trans
    (e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)
  have anti : Antitone (fun i => G.degree (z i)) := fun _ _ h => Tuple.monotone_sort d h
  have image : Finset.univ.image z = Z := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact (e (Tuple.sort d i)).property
    rw [Finset.card_image_of_injective _ z.injective,Finset.card_univ,Fintype.card_fin]
  have bound := outside_bound ds lt hc image anti
  have hd : Ordered G S z b (max 1 (Fintype.card V/r-1)) := by
    intro i
    exact (bound i).trans (Nat.add_le_add_left (by
      simpa using Nat.mul_le_mul_left (t-1-i.val) (le_max_left 1 (Fintype.card V/r-1))) _)
  have last : b = 2 → ∃ x ∈ Z, degIn G S x ≤ 2*b := by
    intro _
    let i : Fin t := ⟨t-1,by omega⟩
    refine ⟨z i,by rw [← image]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    simpa [i,b,S] using bound i
  have hs : ∀ D ∈ blocks G S b, ∃ i, Serves G z D i := by
    intro D hD
    by_contra hn'
    apply block_not_complete ds hb sum hc (away _ _) o last hD
    intro x hx y hy
    rw [← image] at hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    by_contra ne
    exact hn' ⟨i,y,hy,ne⟩
  obtain ⟨c,hc',_⟩ := allocation kk (z := z) (S := S) (by omega) hb sum hn (by rw [image]) o hd hs
  exact ⟨c,hc'⟩

end
end KKOre.Full
