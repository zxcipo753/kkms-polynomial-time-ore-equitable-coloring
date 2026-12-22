module

public import KKOre.LargeClique

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section
universe u
variable {V : Type u} {G J : SimpleGraph V} {S T Q B : Finset V}
  {r : ℕ} {a b w t : V} {c : V → Fin r}

set_option maxHeartbeats 2200000

lemma added_only (G : SimpleGraph V) (a b x y : V)
    (e : (G ⊔ edge a b).Adj x y) (n : ¬ G.Adj x y) :
    (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ x ≠ y :=
  (edge_adj _ _ _ _).mp (((sup_adj _ _ _ _).mp e).resolve_left n)

lemma old_part (h : Part (G ⊔ edge a b) T c) : Part G T c :=
  fun _ hx _ hy e => h _ hx _ hy ((sup_adj _ _ _ _).mpr (Or.inl e))

lemma recolor_block (sub : B ⊆ T) (ha : a ∈ B) (hb : b ∈ B) (ab : a ≠ b)
    (n : ¬ G.Adj a b) (hp : Part G T c) (inj : Set.InjOn c (B : Set V))
    (ht : t ∈ B) (ta : t ≠ a) (tb : t ≠ b) (tw : c t ≠ c w)
    (free : ∀ z ∈ T \ B, G.Adj a z ∨ G.Adj b z → c z ≠ c t)
    {j : Fin r} (choice : j = c a ∨ j = c b) (openj : ∀ z ∈ T \ B, G.Adj t z → c z ≠ j)
    (hw : w ∈ T) (wa : w ≠ a) (wb : w ≠ b) :
    ∃ f, Part G T f ∧ f a ≠ f w ∧ mass T c (c t) < mass T f (c t) := by
  let g := fun x => if x = a ∨ x = b then c t else if x = t then j else c x
  have ga : g a = c t := by simp [g]
  have gb : g b = c t := by simp [g]
  have gt : g t = j := by simp [g,ta,tb]
  have gd : ∀ x, x ≠ a → x ≠ b → x ≠ t → g x = c x :=
    fun _ x y z => by simp [g,x,y,z]
  have jt : j ≠ c t := by
    rcases choice with e|e
    · exact fun q => ta (inj ht ha (q.symm.trans e))
    exact fun q => tb (inj ht hb (q.symm.trans e))
  have other : ∀ x ∈ B, x ≠ a → x ≠ b → x ≠ t → c x ≠ j := by
    intro x hx xa xb _ eq
    rcases choice with e|e
    · exact xa (inj hx ha (eq.trans e))
    exact xb (inj hx hb (eq.trans e))
  have fiber : ∀ x ∈ B, g x = c t → x = a ∨ x = b := by
    intro x hx e
    by_contra! hn
    by_cases xt : x = t
    · subst x; exact jt (gt.symm.trans e)
    exact xt (inj hx ht ((gd _ hn.1 hn.2 xt).symm.trans e))
  have pg : Part G B g := by
    intro x hx y hy e eq
    by_cases xe : x = a ∨ x = b
    · have xg : g x = c t := by rcases xe with rfl|rfl <;> assumption
      have ye := fiber _ hy (eq.symm.trans xg)
      rcases xe with rfl|rfl <;> rcases ye with rfl|rfl <;>
        first | exact e.ne rfl | exact n e | exact n e.symm
    by_cases ye : y = a ∨ y = b
    · have yg : g y = c t := by rcases ye with rfl|rfl <;> assumption
      exact xe (fiber _ hx (eq.trans yg))
    obtain ⟨xa,xb⟩ := not_or.mp xe
    obtain ⟨ya,yb⟩ := not_or.mp ye
    by_cases xt : x = t
    · subst x
      rw [gt,gd _ ya yb (Ne.symm e.ne)] at eq
      exact other _ hy ya yb (Ne.symm e.ne) eq.symm
    by_cases yt : y = t
    · subst y
      rw [gt,gd _ xa xb xt] at eq
      exact other _ hx xa xb xt eq
    rw [gd _ xa xb xt,gd _ ya yb yt] at eq
    exact e.ne (inj hx hy eq)
  have fit : ∀ x ∈ B, ∀ z ∈ T \ B, G.Adj x z → g x ≠ c z := by
    intro x hx z hz e
    by_cases xa : x = a
    · subst x; rw [ga]; exact Ne.symm (free _ hz (Or.inl e))
    by_cases xb : x = b
    · subst x; rw [gb]; exact Ne.symm (free _ hz (Or.inr e))
    by_cases xt : x = t
    · subst x; rw [gt]; exact Ne.symm (openj _ hz e)
    rw [gd x xa xb xt]
    exact hp _ (sub hx) _ (Finset.mem_sdiff.mp hz).1 e
  obtain ⟨f,hf,m,inside,out⟩ := glue (away T B) pg (part_sub hp Finset.sdiff_subset) fit
  rw [sdiff_join sub] at hf m
  have fw : f w = c w := by
    by_cases mw : w ∈ B
    · rw [inside w mw,gd w wa wb (fun q => tw (congrArg c q.symm))]
    exact out w (Finset.mem_sdiff.mpr ⟨hw,mw⟩)
  refine ⟨f,hf,by rw [inside _ ha,ga,fw]; exact tw,?_⟩
  have z := mass_add (away T B) c (c t)
  rw [sdiff_join sub] at z
  have low : 1 < mass B g (c t) := Finset.one_lt_card.mpr
    ⟨a,Finset.mem_filter.mpr ⟨ha,ga⟩,b,Finset.mem_filter.mpr ⟨hb,gb⟩,ab⟩
  have high : mass B c (c t) ≤ 1 := Finset.card_le_one.mpr fun _ hx _ hy =>
    inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  rw [z,m]
  omega

variable [Fintype V] [DecidableRel G.Adj]

lemma two_ports (cap : Cap G S r) (sub : Q ⊆ S) (bs : B ⊆ S \ Q)
    (cl : (G ⊔ edge a b).IsNClique r B) (ha : a ∈ B) : (N_in G Q a).card ≤ 2 := by
  have drop : B.erase b ⊆ insert a (N_in G (S \ Q) a) := by
    intro v hv
    obtain ⟨vb,m⟩ := Finset.mem_erase.mp hv
    by_cases va : v = a
    · exact Finset.mem_insert.mpr (Or.inl va)
    refine Finset.mem_insert_of_mem (adj_in.mpr ⟨?_,bs m⟩)
    by_contra n
    rcases (added_only _ _ _ _ _ (cl.isClique ha m (Ne.symm va)) n).1 with h|h
    · exact vb h.2
    exact va h.2
  have le := (Finset.card_le_card drop).trans (Finset.card_insert_le _ _)
  have := Finset.pred_card_le_card_erase (s := B) (a := b)
  have := cl.card_eq
  have z := deg_split (G := G) sub a
  have d := cap _ (Finset.mem_sdiff.mp (bs ha)).1
  unfold degIn at z d
  omega

lemma third_port (hr : 6 ≤ r) (cap : Cap G S r) (sub : Q ⊆ S)
    (cl : G.IsNClique r Q) (bs : B ⊆ S \ Q)
    (cb : (G ⊔ edge a b).IsNClique r B) (ha : a ∈ B) (hb : b ∈ B) :
    Loose G S Q ∨ ∃ w, Port G S Q w ∧ w ≠ a ∧ w ≠ b := by
  by_cases loose : Loose G S Q
  · exact Or.inl loose
  unfold Loose at loose
  push Not at loose
  right
  by_contra! hn
  have le : Q ⊆ N_in G Q a ∪ N_in G Q b := by
    intro v hv
    obtain ⟨w,hw,e⟩ := loose v hv
    by_cases wa : w = a
    · subst w; exact Finset.mem_union_left _ (adj_in.mpr ⟨e.symm,hv⟩)
    have wb := hn w ⟨hw,v,hv,e⟩ wa
    subst w
    exact Finset.mem_union_right _ (adj_in.mpr ⟨e.symm,hv⟩)
  have := (Finset.card_le_card le).trans (Finset.card_union_le _ _)
  have := two_ports cap sub bs cb ha
  rw [edge_comm] at cb
  have := two_ports cap sub bs cb hb
  have := cl.card_eq
  omega

-- An r-clique using the added edge would permit its two endpoints to
-- take the same color. At most five colors are excluded. After extending
-- across Q the chosen color has gained a vertex, contradicting rigidity.
lemma change_link (hr : 6 ≤ r) (cap : Cap G S r) (sub : Q ⊆ S)
    (cl : G.IsNClique r Q) (l : Link G S Q a b)
    (h : Part (G ⊔ edge a b) (S \ Q) c)
    (bs : B ⊆ S \ Q) (cb : (G ⊔ edge a b).IsNClique r B)
    (ha : a ∈ B) (hb : b ∈ B) (ab : a ≠ b) (na : ¬ G.Adj a b)
    (rig : Rigid G S r) (base : Equal G S c) : False := by
  have cp := cap_link cap sub l
  let J := G ⊔ edge a b
  let T := S \ Q
  have inj := rainbow h bs cb
  have pa : Port G S Q a := (l.resolve_left (fun e => ab e.1)).1
  obtain ⟨w,pw,hw,wa,wb⟩ : ∃ w, (Loose G S Q ∨ Port G S Q w) ∧ w ∈ T ∧
      w ≠ a ∧ w ≠ b := by
    rcases third_port hr cap sub cl bs cb ha hb with lo|⟨z,p,za,zb⟩
    · have ex : ∃ w ∈ B, w ≠ a ∧ w ≠ b := by
        by_contra! hn
        have z := Finset.card_le_card (show B ⊆ ({a,b} : Finset V) from fun v hv =>
          Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun va => Finset.mem_singleton.mpr
            (hn v hv va)))
        rw [cb.card_eq,Finset.card_pair ab] at z
        omega
      obtain ⟨z,hz,za,zb⟩ := ex
      exact ⟨z,Or.inl lo,bs hz,za,zb⟩
    exact ⟨z,Or.inr p,p.1,za,zb⟩
  let N := fun v => N_in J (T \ B) v
  have bound : ∀ v ∈ B, (N v).card ≤ 1 := fun _ hv => one_port cp bs cb hv
  let F := insert (c w) (insert (c a) (insert (c b) ((N a ∪ N b).image c)))
  have small : F.card ≤ 5 := by
    have le := (Finset.card_image_le (f := c) (s := N a ∪ N b)).trans (Finset.card_union_le _ _)
    have := bound _ ha
    have := bound _ hb
    have := Finset.card_insert_le (c b) ((N a ∪ N b).image c)
    have := Finset.card_insert_le (c a) (insert (c b) ((N a ∪ N b).image c))
    have := Finset.card_insert_le (c w) (insert (c a) (insert (c b) ((N a ∪ N b).image c)))
    unfold F; omega
  have ex : ∃ t ∈ B, c t ∉ F := by
    by_contra! hn
    have le := Finset.card_le_card (show B.image c ⊆ F from Finset.image_subset_iff.mpr hn)
    rw [Finset.card_image_of_injOn inj,cb.card_eq] at le
    omega
  obtain ⟨t,ht,notf⟩ := ex
  simp only [F,Finset.mem_insert,not_or] at notf
  obtain ⟨tw,cta,ctb,nt⟩ := notf
  have free : ∀ z ∈ T \ B, G.Adj a z ∨ G.Adj b z → c z ≠ c t := by
    intro z hz e eq
    apply nt
    refine Finset.mem_image.mpr ⟨z,Finset.mem_union.mpr ?_,eq⟩
    exact e.imp (fun u => adj_in.mpr ⟨(sup_adj _ _ _ _).mpr (Or.inl u),hz⟩)
      (fun u => adj_in.mpr ⟨(sup_adj _ _ _ _).mpr (Or.inl u),hz⟩)
  obtain ⟨j,choice,openj⟩ : ∃ j, (j = c a ∨ j = c b) ∧
      ∀ z ∈ T \ B, G.Adj t z → c z ≠ j := by
    by_cases e : ∀ z ∈ T \ B, G.Adj t z → c z ≠ c a
    · exact ⟨_,Or.inl rfl,e⟩
    push Not at e
    obtain ⟨v,hv,tv,cv⟩ := e
    refine ⟨_,Or.inr rfl,fun z hz tz cz => ab (inj ha hb ?_)⟩
    have eq : v = z := Finset.card_le_one.mp (bound _ ht) _
      (adj_in.mpr ⟨(sup_adj _ _ _ _).mpr (Or.inl tv),hv⟩) _
      (adj_in.mpr ⟨(sup_adj _ _ _ _).mpr (Or.inl tz),hz⟩)
    exact cv.symm.trans ((congrArg c eq).trans cz)
  obtain ⟨g,hg,ga,lt⟩ := recolor_block bs ha hb ab na (old_part h) inj ht
    (fun e => cta (congrArg c e)) (fun e => ctb (congrArg c e)) tw free choice openj hw wa wb
  obtain ⟨f,hf,m⟩ := extend_port (by omega) cap sub cl hg
    (pw.imp_right (fun port => ⟨a,w,pa,port,ga⟩))
  have eq : mass S c (c t) = mass S f (c t) := Nat.eq_of_mul_eq_mul_left
    (by omega : 0 < r) ((flat_mass base.2 _).symm.trans (flat_mass (rig f hf) _))
  rw [split_mass base.1 sub cl,m] at eq
  omega

lemma restore (hr : 6 ≤ r) (cap : Cap G S r) (sub : Q ⊆ S) (cl : G.IsNClique r Q)
    (l : Link G S Q a b) (h : Part (G ⊔ edge a b) (S \ Q) c)
    (rig : Rigid G S r) (base : Equal G S c) (bs : B ⊆ S \ Q)
    (cb : (G ⊔ edge a b).IsNClique r B) : G.IsNClique r B := by
  refine ⟨fun x hx y hy ne => ?_,cb.card_eq⟩
  by_contra n
  have bad := added_only _ _ _ _ _ (cb.isClique hx hy ne) n
  rcases bad.1 with ⟨xa,yb⟩|⟨xb,ya⟩
  · subst x; subst y
    exact change_link hr cap sub cl l h bs cb hx hy ne n rig base
  subst x; subst y
  exact change_link hr cap sub cl l h bs cb hy hx (Ne.symm ne) (fun e => n e.symm) rig base

end
end KKOre.Full
