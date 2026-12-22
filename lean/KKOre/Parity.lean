module

public import KKOre.Parts

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section

set_option maxHeartbeats 2200000

variable {V : Type*} {W : Type*} {G : SimpleGraph V} {r m n : ℕ}

lemma bi_card [Fintype V] (hb : IsExceptionalBicliqueAt r G) :
    Fintype.card V = 2*r := by
  obtain ⟨a,_,_,ha,⟨e⟩⟩ := hb
  rw [Fintype.card_congr e.toEquiv, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

lemma count_equiv [Fintype V] [Fintype W] (e : V ≃ W) (c : W → Fin r) (i : Fin r) :
    (colorClass (fun v => c (e v)) i).card = (colorClass c i).card := by
  refine Finset.card_bij (fun v _ => e v)
    (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h => e.injective h) ?_
  intro w hw
  obtain ⟨v,rfl⟩ := e.surjective w
  exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩,rfl⟩

/-- On an odd shore a proper coloring has a fiber of odd size. -/
lemma odd_no_pairs [Fintype V] (hb : IsExceptionalBicliqueAt r G)
    {k : ℕ} {c : V → Fin k} (hp : IsProper G c)
    (pairs : ∀ i, (colorClass c i).card = 0 ∨ (colorClass c i).card = 2) : False := by
  obtain ⟨a,ho,_,_,⟨e⟩⟩ := hb
  let f := fun i : Fin a => c (e.symm (.inl i))
  let A := Finset.univ.image f
  have sz : ∀ j ∈ A, (colorClass f j).card = 2 := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    have eq : (colorClass f (f i)).card = (colorClass c (f i)).card := by
      refine Finset.card_bij (fun u _ => e.symm (.inl u))
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Sum.inl.inj (e.symm.injective h)) ?_
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      obtain ⟨(u|w),rfl⟩ := e.symm.surjective v
      · exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩,rfl⟩
      exact (hp _ _ (e.symm.map_adj_iff.mpr (show
        (completeBipartiteGraph (Fin a) (Fin (2*r-a))).Adj (.inr w) (.inl i) by simp)) hv').elim
    have pos : 0 < (colorClass f (f i)).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    have := pairs (f i)
    omega
  have eq : a = A.card * 2 := by
    calc
      a = (Finset.univ : Finset (Fin a)).card := by simp
      _ = ∑ i ∈ A, (colorClass f i).card := Finset.card_eq_sum_card_image f _
      _ = ∑ _i ∈ A, 2 := Finset.sum_congr rfl sz
      _ = _ := by simp
  obtain ⟨l,hl⟩ := ho
  omega

lemma odd_fails [Fintype V] (hr : 0 < r) (hb : IsExceptionalBicliqueAt r G) :
    ¬ EquitablyColorableFin G r := by
  rintro ⟨c,hc⟩
  have he := isEqualColoring_of_equitablyColorableFin (s := 2) hr
    ((bi_card hb).trans (Nat.mul_comm _ _)) hc
  exact odd_no_pairs hb he.1 (fun i => Or.inr (he.2 i))

lemma bi_near [Fintype V] (hr : 2 ≤ r) (hb : IsExceptionalBicliqueAt r G)
    {a b : Fin r} (hne : a ≠ b) : ∃ c, IsNearColoring G r 2 c a b := by
  obtain ⟨m,ho,hm,hu,⟨e⟩⟩ := hb
  obtain ⟨c,hc,hs,hl,hrest⟩ := color_exceptional_biclique_imbalanced hr ho hm hu hne
  exact ⟨fun v => c (e v),hne,fun x y h => hc _ _ (e.map_adj_iff.mpr h),
    congrArg (· + 1) ((count_equiv e.toEquiv c a).trans hs),
    (count_equiv e.toEquiv c b).trans hl,
    fun j hj hj' => (count_equiv e.toEquiv c j).trans (hrest j hj hj')⟩

lemma cone_degree [Fintype V] [DecidableRel G.Adj] {D : G.ConnectedComponent} {x : V}
    (hx : x ∈ D.supp) (ha : ∀ y ∈ D.supp, y ≠ x → G.Adj x y)
    (hb : IsExceptionalBicliqueAt r (G.induce (D.supp ∩ ({x}ᶜ)))) :
    G.degree x = 2*r := by
  have eq : G.neighborSet x = D.supp ∩ ({x}ᶜ) := by
    ext y
    exact ⟨fun e => ⟨D.mem_supp_of_adj_mem_supp hx e,Ne.symm (show G.Adj x y from e).ne⟩,
      fun h => ha y h.1 h.2⟩
  rw [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,eq,Nat.card_eq_fintype_card]
  exact bi_card hb

lemma no_big_clique (m n : ℕ) (hr : 3 ≤ r) :
    (completeBipartiteGraph (Fin m) (Fin n)).CliqueFree (r+1) := by
  have h : (completeBipartiteGraph (Fin m) (Fin n)).Colorable 2 := by
    simpa using (CompleteBipartiteGraph.bicoloring (Fin m) (Fin n)).colorable
  exact h.cliqueFree (by omega)

lemma degree_without (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x : V)
    (u : ({x}ᶜ : Set V)) :
    (G.induce ({x}ᶜ : Set V)).degree u + (if G.Adj u.val x then 1 else 0) = G.degree u.val := by
  let S := (Finset.univ : Finset V).erase x
  have eq : (G.induce ({x}ᶜ : Set V)).degree u = degIn G S u.val := by
    rw [← card_neighborSet_eq_degree]
    unfold degIn
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun y => ⟨y.val.val,adj_in.mpr ⟨y.property,
          Finset.mem_erase.mpr ⟨y.val.property,Finset.mem_univ _⟩⟩⟩
        invFun := fun y => ⟨⟨y.val,(Finset.mem_erase.mp (adj_in.mp y.property).2).1⟩,
          (adj_in.mp y.property).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [eq,← deg_all G]
  by_cases ha : G.Adj u.val x
  · rw [ite_eq_left ha]
    exact deg_drop (Finset.mem_univ x) ha
  have e : N_in G S u.val = N_in G Finset.univ u.val := by
    ext y
    rw [adj_in,adj_in]
    exact ⟨fun h => ⟨h.1,Finset.mem_univ _⟩,fun h => ⟨h.1,
      Finset.mem_erase.mpr ⟨fun he => ha (he ▸ h.1),h.2⟩⟩⟩
  simp [ha,degIn,e]

theorem tight_star : KKOre.SpecGate.one_vertex_tightness_k1_2r_sub_1 := by
  intro r hr
  dsimp only
  intro j
  let G := completeBipartiteGraph (Fin 1) (Fin (2*r-1))
  let x : Fin 1 ⊕ Fin (2*r-1) := .inl j
  have hd : G.degree x = 2*r-1 := degree_completeBipartiteGraph_inl _ _ _
  have hb : IsExceptionalBicliqueAt r G := ⟨1,⟨0,rfl⟩,le_rfl,by omega,⟨Iso.refl⟩⟩
  have zero : HasOreDegreeLe (G.induce ({x}ᶜ : Set (Fin 1 ⊕ Fin (2*r-1)))) 0 := by
    rintro ⟨(u|u),hu⟩ ⟨(v|v),hv⟩ e
    · exact (hu (congrArg Sum.inl (Subsingleton.elim u j))).elim
    · exact (hu (congrArg Sum.inl (Subsingleton.elim u j))).elim
    · exact (hv (congrArg Sum.inl (Subsingleton.elim v j))).elim
    · change G.Adj (.inr u) (.inr v) at e
      simp [G] at e
  refine ⟨hd,zero,fun u v h => (zero u v h).trans (Nat.zero_le _),?_,odd_fails (by omega) hb⟩
  rintro (hn|⟨D,hx,hall,hbi,_⟩)
  · exact hn (no_big_clique _ _ hr)
  have h := cone_degree (G := G) (x := x) (D := D) (r := r-1) hx hall hbi
  omega

theorem tight_three : KKOre.SpecGate.one_vertex_tightness_k3_2r_sub_3 := by
  intro r hr
  dsimp only
  intro j
  let n := 2*r-3
  let G := completeBipartiteGraph (Fin 3) (Fin n)
  let x : Fin 3 ⊕ Fin n := .inl j
  let H := G.induce ({x}ᶜ : Set (Fin 3 ⊕ Fin n))
  have hd : G.degree x = 2*r-3 := degree_completeBipartiteGraph_inl _ _ _
  have hb : IsExceptionalBicliqueAt r G := ⟨3,⟨1,rfl⟩,by omega,by omega,⟨Iso.refl⟩⟩
  have left : ∀ i : Fin 3, ∀ h, H.degree ⟨.inl i,h⟩ = n := by
    intro i h
    have t := degree_without G x ⟨.inl i,h⟩
    have hconv : H.degree ⟨.inl i, h⟩ + (if G.Adj (.inl i) x then 1 else 0) = G.degree (.inl i) := by
      convert t
    simpa [G, x, degree_completeBipartiteGraph_inl] using hconv
  have right : ∀ i : Fin n, ∀ h, H.degree ⟨.inr i,h⟩ = 2 := by
    intro i h
    have t := degree_without G x ⟨.inr i,h⟩
    have hconv : H.degree ⟨.inr i, h⟩ + (if G.Adj (.inr i) x then 1 else 0) = G.degree (.inr i) := by
      convert t
    have he : G.Adj (.inr i) x := by simp [G,x]
    have hh : G.degree (.inr i) = 3 := degree_completeBipartiteGraph_inr _ _ _
    rw [hh] at hconv
    simp only [he, ↓reduceIte] at hconv
    omega
  have sum : ∀ u v, H.Adj u v → H.degree u + H.degree v = 2*r-1 := by
    rintro ⟨(u|u),hu⟩ ⟨(v|v),hv⟩ e
    · change G.Adj (.inl u) (.inl v) at e
      simp [G] at e
    · rw [left,right]; unfold n; omega
    · rw [right,left]; unfold n; omega
    · change G.Adj (.inr u) (.inr v) at e
      simp [G] at e
  refine ⟨hd,hd.le.trans (by omega),fun u v h => (sum u v h).le,?_,?_,odd_fails (by omega) hb⟩
  · obtain ⟨i,hi⟩ := exists_ne j
    let u : ({x}ᶜ : Set (Fin 3 ⊕ Fin n)) := ⟨.inl i,fun he => hi (Sum.inl.inj he)⟩
    let v : ({x}ᶜ : Set (Fin 3 ⊕ Fin n)) := ⟨.inr ⟨0,by unfold n; omega⟩,by simp [x]⟩
    have e : H.Adj u v := by simp [H,u,v,G]
    exact ⟨u,v,e,sum u v e⟩
  · rintro (hn|⟨D,hx,hall,hbi,_⟩)
    · exact hn (no_big_clique _ _ hr)
    have h := cone_degree (G := G) (x := x) (D := D) (r := r-1) hx hall hbi
    omega

end
end KKOre.Full
