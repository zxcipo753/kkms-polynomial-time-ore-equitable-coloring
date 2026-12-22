module

public import KKOre.Frozen

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {S Q T : Finset V}
  {r : ℕ} {c : V → Fin r} {x y z v w : V}

def Ins (G : SimpleGraph V) (S : Finset V) (c : V → Fin r) (v : V) :=
  S.filter fun x => Solo G S c x v

def Outs (G : SimpleGraph V) (S : Finset V) (c : V → Fin r) (v : V) :=
  S.filter fun x => Solo G S c v x

def Lacks (G : SimpleGraph V) (S : Finset V) (r : ℕ) :=
  ∀ Q ⊆ S, ¬ G.IsNClique r Q

lemma ins_mem : x ∈ Ins G S c v ↔ x ∈ S ∧ Solo G S c x v := Finset.mem_filter

lemma outs_mem : x ∈ Outs G S c v ↔ x ∈ S ∧ Solo G S c v x := Finset.mem_filter

lemma ins_ne : v ∉ Ins G S c v := fun h => (ins_mem.mp h).2.1.ne rfl

lemma arc_sum (G : SimpleGraph V) (S : Finset V) (c : V → Fin r) :
    ∑ v ∈ S, (Ins G S c v).card = ∑ v ∈ S, (Outs G S c v).card := by
  have eq : (∑ v ∈ S, ∑ w ∈ S, if Solo G S c w v then 1 else 0 : ℕ) =
      ∑ w ∈ S, ∑ v ∈ S, if Solo G S c w v then 1 else 0 := Finset.sum_comm
  simpa only [Finset.sum_boole,Nat.cast_id,Ins,Outs] using eq

lemma lacks_bound (free : Lacks G S r) (sub : Q ⊆ S) (cl : G.IsClique (Q : Set V)) :
    Q.card < r := by
  by_contra! h
  obtain ⟨T,ht,sz⟩ := Finset.exists_subset_card_eq h
  exact free T (ht.trans sub) ⟨cl.subset (fun _ hv => ht hv),sz⟩

variable [Fintype V] [DecidableRel G.Adj]

structure Core (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : ℕ) : Prop where
  hr : 3 ≤ r
  cap : Cap G S r
  no : ¬ Near G S r
  lacks : Lacks G S r

lemma incl (k : Core G S r) (h : Equal G S c) (hv : v ∈ S) :
    G.IsClique (↑(insert v (Ins G S c v)) : Set V) := by
  rw [Finset.coe_insert]
  refine IsClique.insert ?_ (fun _ hu _ => (ins_mem.mp hu).2.1.symm)
  exact fun _ ha _ hb ne => incoming_clique h k.no k.cap hv (ins_mem.mp ha).1
    (ins_mem.mp hb).1 ne (ins_mem.mp ha).2 (ins_mem.mp hb).2

omit [Fintype V] [DecidableRel G.Adj] in
lemma inc_sub (hv : v ∈ S) (c : V → Fin r) : insert v (Ins G S c v) ⊆ S :=
  Finset.insert_subset hv (Finset.filter_subset _ _)

lemma out_lower (k : Core G S r) (h : Equal G S c) (hv : v ∈ S) :
    r-2 ≤ (Outs G S c v).card ∧
    (degIn G S v < r → r-1 ≤ (Outs G S c v).card) := by
  by_cases lo : degIn G S v < r
  · have sub : N_in G S v ⊆ Outs G S c v := fun _ hx => outs_mem.mpr
      ⟨(adj_in.mp hx).2,low_solo h k.no hv lo (adj_in.mp hx).2 (adj_in.mp hx).1⟩
    have le := Finset.card_le_card sub
    have d := min_deg h k.no hv
    unfold degIn at d
    omega
  have dup : ∃ x ∈ N_in G S v, ∃ y ∈ N_in G S v, x ≠ y ∧ c x = c y := by
    by_contra! hn
    have inj : Set.InjOn c (↑(N_in G S v) : Set V) := fun _ a _ b e =>
      Classical.byContradiction fun n => hn _ a _ b n e
    have z := count_seen h k.no hv
    rw [Finset.card_image_of_injOn inj] at z
    unfold degIn at lo
    omega
  obtain ⟨a,ha,b,hb,ne,e⟩ := dup
  have inj := unique_rest h k.no k.cap hv ha hb ne e
  have sub : ((N_in G S v).erase a).erase b ⊆ Outs G S c v := by
    intro z hz
    obtain ⟨zb,zm⟩ := Finset.mem_erase.mp hz
    obtain ⟨az,zs⟩ := adj_in.mp (Finset.mem_erase.mp zm).2
    refine outs_mem.mpr ⟨zs,az,fun w hw aw eq => ?_⟩
    by_cases wa : w = a
    · subst w
      exact (zb (inj zm (Finset.mem_erase.mpr ⟨Ne.symm ne,hb⟩) (eq.symm.trans e))).elim
    exact inj (Finset.mem_erase.mpr ⟨wa,adj_in.mpr ⟨aw,hw⟩⟩) zm eq
  have := Finset.card_le_card sub
  have := Finset.card_erase_add_one ha
  have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm ne,hb⟩)
  unfold degIn at lo ⊢
  omega

-- In-neighbors together with their target form a clique. Counting the
-- same arrows by their sources forces equality in both degree bounds.
lemma degrees (k : Core G S r) (h : Equal G S c) (hv : v ∈ S) :
    (Ins G S c v).card = r-2 ∧ (Outs G S c v).card = r-2 ∧ degIn G S v = r := by
  have hi : ∀ u ∈ S, (Ins G S c u).card ≤ r-2 := by
    intro u hu
    have b := lacks_bound k.lacks (inc_sub hu c) (incl k h hu)
    rw [Finset.card_insert_of_notMem ins_ne] at b
    omega
  have le : ∀ u ∈ S, (Ins G S c u).card ≤ (Outs G S c u).card :=
    fun u hu => (hi _ hu).trans (out_lower k h hu).1
  have eq : (Ins G S c v).card = (Outs G S c v).card := by
    by_contra ne
    exact (Finset.sum_lt_sum le ⟨v,hv,lt_of_le_of_ne (le v hv) ne⟩).ne (arc_sum G S c)
  have := hi v hv
  obtain ⟨lb,lt⟩ := out_lower k h hv
  have := k.hr
  have := k.cap v hv
  by_cases lo : degIn G S v < r
  · have := lt lo; omega
  omega

lemma double_at (k : Core G S r) (h : Equal G S c) (hv : v ∈ S) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ c x = c y := by
  by_contra! hn
  have inj : Set.InjOn c (↑(N_in G S v) : Set V) := by
    intro a ha b hb eq
    obtain ⟨ea,sa⟩ := adj_in.mp ha
    obtain ⟨eb,sb⟩ := adj_in.mp hb
    by_contra n
    exact hn a sa b sb ea eb n eq
  have d := count_seen h k.no hv
  rw [Finset.card_image_of_injOn inj] at d
  have e := (degrees k h hv).2.2
  unfold degIn at e
  omega

lemma one_of_two (k : Core G S r) (h : Equal G S c) (hv : v ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (ax : G.Adj v x) (ay : G.Adj v y)
    (ne : x ≠ y) (dif : c x ≠ c y) : Solo G S c v x ∨ Solo G S c v y := by
  by_cases q : Solo G S c v x
  · exact Or.inl q
  have ex : ∃ w ∈ S, G.Adj v w ∧ c w = c x ∧ w ≠ x := by
    by_contra! hn; exact q ⟨ax,hn⟩
  obtain ⟨w,hw,aw,e,wx⟩ := ex
  have inj := unique_rest h k.no k.cap hv (adj_in.mpr ⟨ax,hx⟩)
    (adj_in.mpr ⟨aw,hw⟩) (Ne.symm wx) e.symm
  refine Or.inr ⟨ay,fun u hu au eu => ?_⟩
  have ux : u ≠ x := by intro a; subst u; exact dif eu
  exact inj (Finset.mem_erase.mpr ⟨ux,adj_in.mpr ⟨au,hu⟩⟩)
    (Finset.mem_erase.mpr ⟨Ne.symm ne,adj_in.mpr ⟨ay,hy⟩⟩) eu

lemma repeat_aux (k : Core G S r) (h : Equal G S c) (hv : v ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (ax : G.Adj v x) (ay : G.Adj v y)
    (ne : x ≠ y) (eq : c x = c y) :
    ∃ a ∈ S, ∃ b ∈ S, c a = c x ∧ Solo G S c b a ∧ ¬ G.Adj v b ∧ (a = x ∨ a = y) := by
  by_contra! hn
  let X := Ins G S c x
  let Y := Ins G S c y
  have xin : X ⊆ N_in G S v := by
    intro w hw
    obtain ⟨hs,so⟩ := ins_mem.mp hw
    exact adj_in.mpr ⟨by
      by_contra na
      exact (hn x hx w hs rfl so na).1 rfl,hs⟩
  have yin : Y ⊆ N_in G S v := by
    intro w hw
    obtain ⟨hs,so⟩ := ins_mem.mp hw
    exact adj_in.mpr ⟨by
      by_contra na
      exact (hn y hy w hs eq.symm so na).2 rfl,hs⟩
  have xy : Disjoint X Y := Finset.disjoint_left.mpr fun w hw hw' =>
    ne ((ins_mem.mp hw').2.2 x hx (ins_mem.mp hw).2.1 eq)
  have sub : X ∪ Y ⊆ ((N_in G S v).erase x).erase y := by
    intro w hw
    have a := Finset.union_subset xin yin hw
    have cw : c w ≠ c x := by
      rcases Finset.mem_union.mp hw with e|e
      · exact h.1 _ (ins_mem.mp e).1 _ hx (ins_mem.mp e).2.1
      exact fun q => h.1 _ (ins_mem.mp e).1 _ hy (ins_mem.mp e).2.1 (q.trans eq)
    exact Finset.mem_erase.mpr ⟨fun e => cw ((congrArg c e).trans eq.symm),
      Finset.mem_erase.mpr ⟨fun e => cw (congrArg c e),a⟩⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint xy,Finset.card_erase_of_mem (Finset.mem_erase.mpr
    ⟨Ne.symm ne,adj_in.mpr ⟨ay,hy⟩⟩),Finset.card_erase_of_mem (adj_in.mpr ⟨ax,hx⟩)] at le
  have cx : X.card = r-2 := (degrees k h hx).1
  have cy : Y.card = r-2 := (degrees k h hy).1
  have d := (degrees k h hv).2.2
  have := k.hr
  unfold degIn at d
  omega

end
end KKOre.Full
