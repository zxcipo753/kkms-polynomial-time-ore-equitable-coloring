module

public import KKOre.Reduction

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S Q T : Finset V} {r : ℕ} {v x y z : V} {c : V → Fin r}

set_option maxHeartbeats 1600000

lemma two_arcs (k : Core G S r) (h : Equal G S c) (sub : Q ⊆ S) (cl : G.IsClique (Q : Set V))
    (hv : v ∈ S) (vn : v ∉ Q) (hx : x ∈ Q) (hy : y ∈ Q) (xy : x ≠ y)
    (ax : Solo G S c v x) (ay : Solo G S c v y) :
    ∀ w ∈ Q, G.Adj v w := by
  intro w hw
  by_cases wx : w = x
  · exact wx.symm ▸ ax.1
  by_cases wy : w = y
  · exact wy.symm ▸ ay.1
  have vw : v ≠ w := fun e => vn (e.symm ▸ hw)
  have dif := h.1 _ (sub hx) _ (sub hy) (cl hx hy xy)
  rcases one_of_two k h (sub hw) (sub hx) (sub hy) (cl hw hx wx) (cl hw hy wy) xy dif with a|a
  · exact incoming_clique h k.no k.cap (sub hx) hv (sub hw) vw ax a
  exact incoming_clique h k.no k.cap (sub hy) hv (sub hw) vw ay a

-- Intersecting cliques of order r-1 share at least r-3 vertices.
-- For r ≥ 6, any vertex of one outside the other points to at least
-- two of the common vertices and would complete a clique of order r.
lemma overlap (hr : 6 ≤ r) (k : Core G S r) (h : Equal G S c)
    (qs : Q ⊆ S) (ts : T ⊆ S) (cq : G.IsClique (Q : Set V)) (ct : G.IsClique (T : Set V))
    (nq : Q.card+1 = r) (nt : T.card+1 = r) (qv : v ∈ Q) (tv : v ∈ T) : T = Q := by
  have un : Q ∪ T ⊆ insert v (N_in G S v) := by
    intro z hz
    by_cases vz : v = z
    · exact Finset.mem_insert.mpr (Or.inl vz.symm)
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp hz with m|m
    · exact adj_in.mpr ⟨cq qv m vz,qs m⟩
    exact adj_in.mpr ⟨ct tv m vz,ts m⟩
  have un' := (Finset.card_le_card un).trans (Finset.card_insert_le _ _)
  have dv := k.cap v (qs qv)
  unfold degIn at dv
  have count := Finset.card_union_add_card_inter Q T
  obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd⟩ := Finset.two_lt_card.mp
    (by omega : 2 < (Q ∩ T).card)
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro w hw
  by_contra wn
  have go : ∀ u ∈ Q ∩ T, ∀ z ∈ Q ∩ T, u ≠ z → Solo G S c w u ∨ Solo G S c w z := by
    intro u hu z hz ne
    obtain ⟨uq,ut⟩ := Finset.mem_inter.mp hu
    obtain ⟨zq,zt⟩ := Finset.mem_inter.mp hz
    exact one_of_two k h (ts hw) (qs uq) (qs zq)
      (ct hw ut (fun e => wn (e.symm ▸ uq))) (ct hw zt (fun e => wn (e.symm ▸ zq))) ne
      (h.1 _ (qs uq) _ (qs zq) (cq uq zq ne))
  have all : ∀ z ∈ Q, G.Adj w z := by
    have step : ∀ u ∈ Q ∩ T, ∀ z ∈ Q ∩ T, u ≠ z → Solo G S c w u →
        Solo G S c w z → ∀ p ∈ Q, G.Adj w p := fun u hu z hz ne =>
      two_arcs k h qs cq (ts hw) wn (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hz).1 ne
    rcases go _ ha _ hb ab with sa|sb
    · rcases go _ hb _ hd bd with sb|sd
      · exact step _ ha _ hb ab sa sb
      exact step _ ha _ hd ad sa sd
    rcases go _ ha _ hd ad with sa|sd
    · exact step _ ha _ hb ab sa sb
    exact step _ hb _ hd bd sb sd
  have ci : G.IsClique (↑(insert w Q) : Set V) := by
    rw [Finset.coe_insert]
    exact cq.insert fun x hx _ => all x hx
  have bound := lacks_bound k.lacks (Finset.insert_subset (ts hw) qs) ci
  rw [Finset.card_insert_of_notMem wn] at bound
  omega

lemma same_arrows (hr : 6 ≤ r) (k : Core G S r) (h : Equal G S c) (hv : v ∈ S) :
    Outs G S c v = Ins G S c v := by
  have sz : ∀ z ∈ S, (insert z (Ins G S c z)).card+1 = r := by
    intro z hz
    rw [Finset.card_insert_of_notMem ins_ne,(degrees k h hz).1]; omega
  apply Finset.eq_of_subset_of_card_le _ (le_of_eq ((degrees k h hv).1.trans (degrees k h hv).2.1.symm))
  intro z hz
  obtain ⟨zs,so⟩ := outs_mem.mp hz
  have eq := overlap hr k h (inc_sub hv c) (inc_sub zs c) (incl k h hv) (incl k h zs)
    (sz v hv) (sz z zs) (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (ins_mem.mpr ⟨hv,so⟩))
  have m : z ∈ insert v (Ins G S c v) := by rw [← eq]; exact Finset.mem_insert_self _ _
  exact (Finset.mem_insert.mp m).resolve_left (Ne.symm so.1.ne)

lemma large_clique (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hr : 6 ≤ r)
    (cap : Cap G S r) (no : ¬ Near G S r) (h : Equal G S c) (hn : S.Nonempty) :
    ∃ Q ⊆ S, G.IsNClique r Q := by
  by_contra! free
  have k : Core G S r := ⟨by omega,cap,no,free⟩
  obtain ⟨v,hv⟩ := hn
  obtain ⟨x,hx,y,hy,ax,ay,ne,e⟩ := double_at k h hv
  obtain ⟨f,a,hf,ha,so,_,keep⟩ := prepare_trade kk k h hv hx hy ax ay ne e
  have ca := keep a ha so.1 rfl
  have sz : ∀ g : V → Fin r, Equal G S g → (insert v (Ins G S g v)).card+1 = r := by
    intro g hg
    rw [Finset.card_insert_of_notMem ins_ne,(degrees k hg hv).1]; omega
  have eq := overlap hr k h (inc_sub hv c) (inc_sub hv f) (incl k h hv) (incl k hf hv)
    (sz _ h) (sz _ hf) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have m : a ∈ insert v (Ins G S c v) := by
    rw [← eq,← same_arrows hr k hf hv]
    exact Finset.mem_insert_of_mem (outs_mem.mpr ⟨ha,so⟩)
  rw [← same_arrows hr k h hv] at m
  have old := (outs_mem.mp ((Finset.mem_insert.mp m).resolve_left (Ne.symm so.1.ne))).2
  exact ne ((old.2 _ hx ax ca.symm).trans (old.2 _ hy ay (e.symm.trans ca.symm)).symm)

end
end KKOre.Full
