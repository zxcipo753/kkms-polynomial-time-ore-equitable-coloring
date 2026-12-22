module

public import KKOre.Restore

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section
set_option maxHeartbeats 1600000
universe u
variable {V : Type u} {G J : SimpleGraph V} {S Q T : Finset V}
  {r : ℕ} {A : Set V}

def Tiled (G : SimpleGraph V) (S : Finset V) (r : ℕ) :=
  ∃ (m : ℕ) (p : Fin m → Finset V), (∀ i, p i ⊆ S ∧ G.IsNClique r (p i)) ∧
    ∀ v ∈ S, ∃! i, v ∈ p i

lemma tile_add (sub : Q ⊆ S) (cl : G.IsNClique r Q) (t : Tiled J (S \ Q) r)
    (back : ∀ B ⊆ S \ Q, J.IsNClique r B → G.IsNClique r B) : Tiled G S r := by
  obtain ⟨m,p,blocks,uniq⟩ := t
  let d : Fin (m+1) → Finset V := fun i => Fin.cases Q p i
  have zero : d 0 = Q := rfl
  have succ : ∀ i : Fin m, d i.succ = p i := fun _ => rfl
  refine ⟨m+1,d,fun i => ?_,fun v hv => ?_⟩
  · refine Fin.cases ⟨sub,cl⟩ (fun j => ?_) i
    exact ⟨(blocks j).1.trans Finset.sdiff_subset,back _ (blocks j).1 (blocks j).2⟩
  by_cases q : v ∈ Q
  · refine ⟨0,q,fun j => ?_⟩
    refine Fin.cases (fun _ => rfl) (fun i hi => ?_) j
    dsimp only at hi
    rw [succ] at hi
    exact ((Finset.mem_sdiff.mp ((blocks i).1 hi)).2 q).elim
  obtain ⟨i,hi,u⟩ := uniq v (Finset.mem_sdiff.mpr ⟨hv,q⟩)
  refine ⟨i.succ,by dsimp only; rw [succ]; exact hi,fun j => ?_⟩
  refine Fin.cases (fun e => (q (zero ▸ e)).elim) (fun a ha => ?_) j
  dsimp only at ha
  rw [succ] at ha
  exact congrArg Fin.succ (u _ ha)

-- The recursive tiling is obtained in a graph with at most one added
-- edge. Restore each clique before adjoining the deleted clique Q.
lemma tiling (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) [Fintype V] [DecidableRel G.Adj]
    (hr : 6 ≤ r) (cap : Cap G S r) (rig : Rigid G S r)
    (base : ∃ c : V → Fin r, Part G S c) : Tiled G S r := by
  induction S using Finset.strongInductionOn generalizing G with
  | _ S ih =>
    by_cases hn : S.Nonempty
    case neg => exact ⟨0,fun _ => ∅,fun i => Fin.elim0 i,fun x hx => (hn ⟨x,hx⟩).elim⟩
    obtain ⟨c,hc⟩ := base
    have eq : Equal G S c := ⟨hc,rig _ hc⟩
    obtain ⟨Q,sub,cl⟩ := large_clique kk hr cap (flat_no_near rig) eq hn
    obtain ⟨a,b,l,p⟩ := find_link (by omega) hc sub cl
    have cp := cap_link cap sub l
    have rig' : Rigid (G ⊔ edge a b) (S \ Q) r := by
      intro d hd
      obtain ⟨f,hf,m⟩ := extend_link (by omega) cap sub cl l hd
      intro i j
      have := rig f hf i j
      rw [m,m] at this
      omega
    have t : Tiled (G ⊔ edge a b) (S \ Q) r :=
      ih _ (sub_strict sub cl (by omega)) (G := G ⊔ edge a b) cp rig' ⟨c,p⟩
    exact tile_add sub cl t (fun _ bs cb => restore hr cap sub cl l p rig eq bs cb)

lemma tiled_equiv (t : Tiled G S r) (ha : ∀ v, v ∈ S ↔ v ∈ A) :
    ∃ (m : ℕ) (e : A ≃ Fin m × Fin r), ∀ i (a b : Fin r), a ≠ b →
      (G.induce A).Adj (e.symm (i,a)) (e.symm (i,b)) := by
  obtain ⟨m,p,b,u⟩ := t
  let q : ∀ i, Fin r ≃ ↥(p i) := fun i =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,(b i).2.card_eq])).symm
  let f : Fin m × Fin r → A := fun z =>
    ⟨(q z.1 z.2).val,(ha _).mp ((b z.1).1 (q z.1 z.2).property)⟩
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,d⟩ e
    have val : (q i a).val = (q j d).val := congrArg Subtype.val e
    have same : i = j := (u _ ((b i).1 (q i a).property)).unique (q i a).property
      (by rw [val]; exact (q j d).property)
    subst j
    have := (q i).injective (Subtype.ext val)
    rw [this]
  have surj : Function.Surjective f := by
    intro v
    obtain ⟨i,hi,_⟩ := u v.val ((ha _).mpr v.property)
    obtain ⟨a,h⟩ := (q i).surjective ⟨v.val,hi⟩
    exact ⟨(i,a),Subtype.ext (congrArg (Subtype.val : ↥(p i) → V) h)⟩
  refine ⟨m,(Equiv.ofBijective f ⟨inj,surj⟩).symm,fun i a d ne => ?_⟩
  exact (b i).2.isClique (q i a).property (q i d).property (fun e =>
    ne ((q i).injective (Subtype.ext e)))

lemma equiv_equal [Fintype V] {m : ℕ} (e : V ≃ Fin m × Fin r)
    (cl : ∀ i (a b : Fin r), a ≠ b → G.Adj (e.symm (i,a)) (e.symm (i,b)))
    {c : V → Fin r} (h : IsProper G c) : Flat (mass Finset.univ c) := by
  let g := fun i a => c (e.symm (i,a))
  have inj : ∀ i, Function.Injective (g i) := by
    intro i a b he
    by_contra n
    exact h _ _ (cl i a b n) he
  have sz (j) : mass Finset.univ c j = (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun v _ => (e v).1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro v hv w hw eq
      have gv : g (e v).1 (e v).2 = j := by simpa [g] using (Finset.mem_filter.mp hv).2
      have gw : g (e w).1 (e w).2 = j := by simpa [g] using (Finset.mem_filter.mp hw).2
      rw [eq] at gv
      exact e.injective (Prod.ext eq (inj _ (gv.trans gw.symm)))
    intro i _
    obtain ⟨a,ha⟩ := (Finite.injective_iff_surjective.mp (inj i)) j
    exact ⟨e.symm (i,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,by simp⟩
  exact fun i j => (sz i).trans (sz j).symm

lemma rigid_iff [Fintype A] (hr : 0 < r) (ha : ∀ v, v ∈ S ↔ v ∈ A) :
    Rigid G S r ↔ ∀ f : A → Fin r, IsProper (G.induce A) f → Flat (mass Finset.univ f) := by
  constructor
  · intro rig f hf i j
    obtain ⟨c,hc,m⟩ := pull (G := G) ha hr hf
    have eq := rig c hc i j
    rw [m,m] at eq
    exact eq
  intro rig c hc i j
  let f := fun v : A => c v.val
  have pf : IsProper (G.induce A) f := fun v w => hc _ ((ha _).mpr v.property)
    _ ((ha _).mpr w.property)
  have size (k) : mass Finset.univ f k = mass S c k := by
    refine Finset.card_bij (fun v _ => v.val) (fun v hv =>
      Finset.mem_filter.mpr ⟨(ha _).mpr v.property,(Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ e => Subtype.ext e) ?_
    intro v hv
    obtain ⟨vs,cv⟩ := Finset.mem_filter.mp hv
    exact ⟨⟨v,(ha _).mp vs⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,cv⟩,rfl⟩
  rw [← size,← size]
  exact rig f pf i j

theorem exact_criterion (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.disconnected_exact_criterion.{u} := by
  intro V _ G _ r hr ho cf
  have free := no_component_clique (by omega) ho cf
  constructor
  · intro fail
    obtain ⟨H,hb⟩ : ∃ H : G.ConnectedComponent, IsExceptionalBicliqueAt r (G.induce H.supp) := by
      by_contra hn
      exact fail (kk G hr ho cf (fun C m hm hl hu e => hn ⟨C,m,hm,hl,hu,e⟩))
    let D := H.supp.toFinset
    have bi : Bi G r D := by unfold Bi D; rw [Set.coe_toFinset]; exact hb
    obtain ⟨dv,⟨c,hc,flat⟩,no⟩ := remainder kk hr (ore_all ho) free
      (fun good => fail (good_all.mp good)) (Finset.subset_univ D) bi
    have o := ore_sub (ore_all ho) (Finset.sdiff_subset : Finset.univ \ D ⊆ Finset.univ)
    have e : Equal G (Finset.univ \ D) c := ⟨hc,flat⟩
    have rig := rigid_of_equal kk hr (cap_of_ore hr e no o) no ⟨c,e⟩
    rw [Finset.card_univ] at dv
    refine ⟨dv,H,hb,?_⟩
    exact (rigid_iff (G := G) (S := Finset.univ \ D) (r := r) (A := H.suppᶜ)
      (by omega) (by intro v; simp [D])).mp rig
  rintro ⟨dv,H,hb,rig⟩ good
  let D := H.supp.toFinset
  have bi : Bi G r D := by unfold Bi D; rw [Set.coe_toFinset]; exact hb
  have rs : Rigid G (Finset.univ \ D) r :=
    (rigid_iff (G := G) (S := Finset.univ \ D) (r := r) (A := H.suppᶜ)
      (by omega) (by intro v; simp [D])).mpr rig
  exact rigid_prevents hr (Finset.subset_univ D) bi (by rwa [Finset.card_univ]) rs
    (good_all.mpr good)

theorem factor_criterion (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.equal_coloring_iff_kr_factor_ge_6.{u} := by
  intro V _ G _ r hr ho _ cf H _
  let S := Finset.univ \ H.supp.toFinset
  have ha : ∀ v, v ∈ S ↔ v ∈ H.suppᶜ := by intro v; simp [S]
  constructor
  · intro rig
    have rs : Rigid G S r := (rigid_iff (G := G) (S := S) (r := r) (by omega) ha).mpr rig
    have no := flat_no_near rs
    have o := ore_sub (ore_all ho) (Finset.subset_univ S)
    obtain ⟨c,hc,_⟩ := (good_or_near kk (by omega) o
      (no_component_clique (by omega) ho cf)).resolve_right no
    have cap := cap_of_ore (by omega) (c := c) ⟨hc,rs c hc⟩ no o
    exact tiled_equiv (tiling kk hr cap rs ⟨c,hc⟩) ha
  rintro ⟨m,e,cl⟩ c h
  exact equiv_equal e cl h

end
end KKOre.Full
