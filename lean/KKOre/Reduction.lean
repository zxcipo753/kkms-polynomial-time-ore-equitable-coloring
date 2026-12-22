module

public import KKOre.Classes
public import Mathlib.Combinatorics.SimpleGraph.Operations

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section

set_option maxHeartbeats 1800000
universe u
variable {V : Type u} {G J : SimpleGraph V} {S Q B T : Finset V}
  {r s : ℕ} {x y a b : V} {c : V → Fin r}

def Port (G : SimpleGraph V) (S Q : Finset V) (a : V) :=
  a ∈ S \ Q ∧ ∃ v ∈ Q, G.Adj v a

def Loose (G : SimpleGraph V) (S Q : Finset V) :=
  ∃ v ∈ Q, ∀ w ∈ S \ Q, ¬ G.Adj v w

-- A loose clique vertex leaves a free position in Hall's matching.
-- Otherwise enforce distinct colors at two outside neighbors by an
-- extra edge. Taking a = b adds no edge in the loose case.
def Link (G : SimpleGraph V) (S Q : Finset V) (a b : V) :=
  (a = b ∧ Loose G S Q) ∨ (Port G S Q a ∧ Port G S Q b ∧ a ≠ b)

lemma rainbow (h : Part G S c) (sub : Q ⊆ S) (cl : G.IsNClique r Q) :
    Set.InjOn c (Q : Set V) := by
  intro u hu v hv e
  by_contra n
  exact h _ (sub hu) _ (sub hv) (cl.isClique hu hv n) e

lemma split_mass (h : Part G S c) (sub : Q ⊆ S) (cl : G.IsNClique r Q) (i : Fin r) :
    mass S c i = mass (S \ Q) c i + 1 := by
  have z := mass_add (away S Q) c i
  rwa [sdiff_join sub,rainbow_mass (rainbow h sub cl) cl.card_eq,Nat.add_comm] at z

lemma flat_delete (h : Equal G S c) (sub : Q ⊆ S) (cl : G.IsNClique r Q) :
    Equal G (S \ Q) c := by
  refine ⟨part_sub h.1 Finset.sdiff_subset,fun i j => ?_⟩
  have e := h.2 i j
  rw [split_mass h.1 sub cl,split_mass h.1 sub cl] at e
  omega

lemma lacks_of_part (h : Part G S c) : Lacks G S (r+1) := by
  intro Q sub cl
  have inj : Set.InjOn c (Q : Set V) := by
    intro u hu v hv e
    by_contra n
    exact h _ (sub hu) _ (sub hv) (cl.isClique hu hv n) e
  have le := Finset.card_le_univ (Q.image c)
  rw [Finset.card_image_of_injOn inj,cl.card_eq,Fintype.card_fin] at le
  omega

lemma sub_strict (sub : Q ⊆ S) (cl : G.IsNClique r Q) (hr : 0 < r) : S \ Q ⊂ S := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (cl.card_eq.symm ▸ hr : 0 < Q.card)
  exact ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp (h (sub hv))).2 hv⟩

lemma find_link (hr : 0 < r) (h : Part G S c) (sub : Q ⊆ S) (cl : G.IsNClique r Q) :
    ∃ a b, Link G S Q a b ∧ Part (G ⊔ edge a b) (S \ Q) c := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (cl.card_eq.symm ▸ hr : 0 < Q.card)
  by_cases l : Loose G S Q
  · exact ⟨v,v,Or.inl ⟨rfl,l⟩,by rw [sup_edge_self]; exact part_sub h Finset.sdiff_subset⟩
  unfold Loose at l
  push Not at l
  obtain ⟨a,ha,va⟩ := l v hv
  have ma := rainbow_mass (rainbow h sub cl) cl.card_eq (c a)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (Q.filter fun z => c z = c a).card from
    Nat.zero_lt_one.trans_eq ma.symm)
  obtain ⟨uq,cu⟩ := Finset.mem_filter.mp hu
  obtain ⟨b,hb,ub⟩ := l _ uq
  have ne : c a ≠ c b := fun eq =>
    h _ (sub uq) _ (Finset.mem_sdiff.mp hb).1 ub (cu.trans eq)
  refine ⟨a,b,Or.inr ⟨⟨ha,v,hv,va⟩,⟨hb,u,uq,ub⟩,fun e => ne (congrArg c e)⟩,?_⟩
  intro x hx y hy e
  rcases (sup_adj _ _ _ _).mp e with g|g
  · exact h _ (Finset.mem_sdiff.mp hx).1 _ (Finset.mem_sdiff.mp hy).1 g
  rcases ((edge_adj _ _ _ _).mp g).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne
  exact Ne.symm ne

variable [Fintype V] [DecidableRel G.Adj]

lemma cap_ore (cap : Cap G S r) : Ore G S r :=
  fun u hu v hv _ => by have := cap _ hu; have := cap _ hv; omega

lemma cap_sub (cap : Cap G S r) (sub : T ⊆ S) : Cap G T r :=
  fun v hv => (deg_mono sub v).trans (cap _ (sub hv))

lemma port_cost (cap : Cap G S r) (sub : Q ⊆ S) (p : Port G S Q a) : degIn G (S \ Q) a < r := by
  obtain ⟨ha,v,hv,e⟩ := p
  have := cost_one (sub hv) (fun h => (Finset.mem_sdiff.mp h).2 hv)
    (Finset.sdiff_subset : S \ Q ⊆ S) e.symm
  exact Nat.lt_of_succ_le (this.trans (cap _ (Finset.mem_sdiff.mp ha).1))

lemma edge_degree (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (a b v : V) :
    degIn (G ⊔ edge a b) T v ≤ degIn G T v + (if v = a ∨ v = b then 1 else 0) := by
  by_cases h : v = a ∨ v = b
  · simp only [h,↓reduceIte]
    let w := if v = a then b else a
    have sub : N_in (G ⊔ edge a b) T v ⊆ insert w (N_in G T v) := by
      intro u hu
      obtain ⟨e,ut⟩ := adj_in.mp hu
      rcases (sup_adj _ _ _ _).mp e with g|g
      · exact Finset.mem_insert_of_mem (adj_in.mpr ⟨g,ut⟩)
      apply Finset.mem_insert.mpr
      left
      obtain ⟨s,n⟩ := (edge_adj _ _ _ _).mp g
      rcases s with ⟨va,ub⟩|⟨_,ua⟩
      · simpa [w,va] using ub
      have va : v ≠ a := fun e' => n (e'.trans ua.symm)
      simpa [w,va] using ua
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  simp only [h,↓reduceIte,Nat.add_zero]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨e,ut⟩ := adj_in.mp hu
  rcases (sup_adj _ _ _ _).mp e with g|g
  · exact adj_in.mpr ⟨g,ut⟩
  exact (h (((edge_adj _ _ _ _).mp g).1.imp And.left And.left)).elim

lemma cap_link (cap : Cap G S r) (sub : Q ⊆ S) (l : Link G S Q a b) :
    Cap (G ⊔ edge a b) (S \ Q) r := by
  rcases l with ⟨rfl,_⟩|⟨pa,pb,_⟩
  · have h := cap_sub cap (Finset.sdiff_subset (t := Q))
    have heq : G ⊔ edge a a = G := sup_edge_self G a
    intro v hv
    have hN : N_in (G ⊔ edge a a) (S \ Q) v = N_in G (S \ Q) v := by
      ext u; simp only [adj_in, heq]
    change (N_in (G ⊔ edge a a) (S \ Q) v).card ≤ r
    rw [hN]
    exact h v hv
  intro v hv
  apply (edge_degree G _ a b v).trans
  split
  next e =>
    rcases e with rfl|rfl
    · exact port_cost cap sub pa
    exact port_cost cap sub pb
  next => exact (Nat.add_zero _).le.trans (cap_sub cap Finset.sdiff_subset _ hv)

lemma one_port (cap : Cap G S r) (sub : Q ⊆ S) (cl : G.IsNClique r Q)
    (hx : x ∈ Q) : (N_in G (S \ Q) x).card ≤ 1 := by
  have := deg_split (G := G) sub x
  have := deg_clique cl.isClique hx
  have := cl.card_eq
  have := cap x (sub hx)
  change degIn G (S \ Q) x ≤ 1
  omega

lemma extend_port (hr : 0 < r) (cap : Cap G S r) (sub : Q ⊆ S) (cl : G.IsNClique r Q)
    (hp : Part G (S \ Q) c)
    (diff : Loose G S Q ∨ ∃ a b, Port G S Q a ∧ Port G S Q b ∧ c a ≠ c b) :
    ∃ f, Part G S f ∧ ∀ i, mass S f i = mass (S \ Q) c i+1 := by
  have one : ∀ y ∈ Q, ∀ u ∈ S \ Q, ∀ v ∈ S \ Q, G.Adj y u → G.Adj y v → u = v :=
    fun _ hy _ hu _ hv eu ev => Finset.card_le_one.mp (one_port cap sub cl hy) _
      (adj_in.mpr ⟨eu,hu⟩) _ (adj_in.mpr ⟨ev,hv⟩)
  apply rainbow_extend hr cl.card_eq sub hp one
  intro i
  rcases diff with ⟨v,hv,l⟩|⟨a,b,⟨ha,y,hy,ya⟩,⟨hb,z,hz,zb⟩,ab⟩
  · exact ⟨v,hv,fun w hw e => (l _ hw e).elim⟩
  by_cases ca : c a = i
  · exact ⟨z,hz,fun w hw e q => ab (ca.trans (q.symm.trans (congrArg c (one z hz w hw b hb e zb))))⟩
  exact ⟨y,hy,fun w hw e q => ca ((congrArg c (one y hy a ha w hw ya e)).trans q)⟩

lemma extend_link (hr : 0 < r) (cap : Cap G S r) (sub : Q ⊆ S) (cl : G.IsNClique r Q)
    (l : Link G S Q a b) (hp : Part (G ⊔ edge a b) (S \ Q) c) :
    ∃ f, Part G S f ∧ ∀ i, mass S f i = mass (S \ Q) c i+1 := by
  apply extend_port hr cap sub cl (c := c)
    (fun _ hu _ hv e => hp _ hu _ hv ((sup_adj _ _ _ _).mpr (Or.inl e)))
  rcases l with ⟨_,lo⟩|⟨pa,pb,ab⟩
  · exact Or.inl lo
  exact Or.inr ⟨a,b,pa,pb,hp _ pa.1 _ pb.1 ((sup_adj _ _ _ _).mpr
    (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,ab⟩)))⟩

lemma no_link (hr : 0 < r) (cap : Cap G S r) (sub : Q ⊆ S) (cl : G.IsNClique r Q)
    (l : Link G S Q a b) (no : ¬ Near G S r) : ¬ Near (G ⊔ edge a b) (S \ Q) r := by
  rintro ⟨c,hp,s,i,j,ne,lo,high,mid⟩
  obtain ⟨f,hf,m⟩ := extend_link hr cap sub cl l hp
  exact no ⟨f,hf,s+1,i,j,ne,by rw [m]; omega,by rw [m,high],
    fun t ti tj => by rw [m,mid t ti tj]⟩

lemma rigid_of_equal (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hr : 3 ≤ r)
    (cap : Cap G S r) (no : ¬ Near G S r) (base : ∃ c : V → Fin r, Equal G S c) :
    Rigid G S r := by
  induction S using Finset.strongInductionOn generalizing G with
  | _ S ih =>
    obtain ⟨c,hc⟩ := base
    by_cases free : Lacks G S r
    · exact core_rigid kk ⟨hr,cap,no,free⟩ hc
    unfold Lacks at free
    push Not at free
    obtain ⟨Q,sub,cl⟩ := free
    intro d hd
    obtain ⟨a,b,l,dp⟩ := find_link (by omega) hd sub cl
    have cp := cap_link cap sub l
    have nn := no_link (by omega) cap sub cl l no
    obtain ⟨f,hf,he⟩ := (local_alt kk hr (cap_ore cp) (lacks_of_part dp)).resolve_right nn
    let i : Fin r := ⟨0,by omega⟩
    have sz := flat_mass (flat_delete hc sub cl).2 i
    have ef : Equal (G ⊔ edge a b) (S \ Q) f :=
      ⟨hf,fun j t => (mass_exact he sz j).trans (mass_exact he sz t).symm⟩
    have equal := ih _ (sub_strict sub cl (by omega)) (G := G ⊔ edge a b) cp nn ⟨f,ef⟩ d dp
    intro j t
    rw [split_mass hd sub cl,split_mass hd sub cl,equal j t]

end
end KKOre.Full
