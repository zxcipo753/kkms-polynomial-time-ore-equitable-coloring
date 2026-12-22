module

public import KKOre.Arrows

@[expose] public section

open SimpleGraph Classical
namespace KKOre.Full
noncomputable section
set_option maxHeartbeats 2400000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {c : V → Fin 3} {x y z w a b u v : V}

lemma cubic_in (k : Core G S 3) (h : Equal G S c) (hv : v ∈ S) :
    ∃ x ∈ S, Solo G S c x v := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [(degrees k h hv).1]; decide :
    0 < (Ins G S c v).card)
  exact ⟨x,ins_mem.mp hx⟩

lemma cubic_out (k : Core G S 3) (h : Equal G S c) (hv : v ∈ S) :
    ∃ x ∈ S, Solo G S c v x := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [(degrees k h hv).2.1]; decide :
    0 < (Outs G S c v).card)
  exact ⟨x,outs_mem.mp hx⟩

lemma unique_in (k : Core G S 3) (h : Equal G S c) (hv : v ∈ S) (hx : x ∈ S)
    (hy : y ∈ S) (a : Solo G S c x v) (b : Solo G S c y v) : x = y :=
  Finset.card_le_one.mp (by rw [(degrees k h hv).1]) _
    (ins_mem.mpr ⟨hx,a⟩) _ (ins_mem.mpr ⟨hy,b⟩)

lemma triangle (k : Core G S 3) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (a : G.Adj x y) (b : G.Adj x z) : ¬ G.Adj y z := fun d =>
  k.lacks {x,y,z} (by simp [Finset.insert_subset_iff,hx,hy,hz]) (is3Clique_triple_iff.mpr ⟨a,b,d⟩)

lemma cubic (k : Core G S 3) (h : Equal G S c) (hv : v ∈ S) (hx : x ∈ S)
    (so : Solo G S c v x) :
    ∃ a ∈ S, ∃ b ∈ S, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ c a = c b ∧
      c a ≠ c x ∧ ∀ u ∈ S, G.Adj v u → u = x ∨ u = a ∨ u = b := by
  obtain ⟨a,ha,b,hb,ea,eb,ne,e⟩ := double_at k h hv
  have dif : c a ≠ c x := fun eq => ne ((so.2 _ ha ea eq).trans
    (so.2 _ hb eb (e.symm.trans eq)).symm)
  have xa : x ≠ a := fun q => dif (congrArg c q.symm)
  have xb : x ≠ b := fun q => dif (e.trans (congrArg c q.symm))
  have eq : ({x,a,b} : Finset V) = N_in G S v := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (adj_in.mpr ⟨so.1,hx⟩) (Finset.insert_subset
        (adj_in.mpr ⟨ea,ha⟩) (Finset.singleton_subset_iff.mpr (adj_in.mpr ⟨eb,hb⟩)))
    have d := (degrees k h hv).2.2
    unfold degIn at d
    exact le_of_eq (d.trans (Finset.card_triple_eq_three_iff.mpr ⟨xa,xb,ne⟩).symm)
  refine ⟨a,ha,b,hb,ea,eb,ne,e,dif,fun u hu eu => ?_⟩
  have : u ∈ N_in G S v := adj_in.mpr ⟨eu,hu⟩
  simpa only [← eq,Finset.mem_insert,Finset.mem_singleton] using this

omit [Fintype V] [DecidableRel G.Adj] in
lemma palette3 {i j l : Fin 3} (a : i ≠ j) (b : i ≠ l) (d : j ≠ l)
    (p : Fin 3) : p = i ∨ p = j ∨ p = l := by omega

lemma no_two_mutual (k : Core G S 3) (h : Equal G S c) (hx : x ∈ S)
    (hy : y ∈ S) (hw : w ∈ S) (hz : z ∈ S)
    (xy : Solo G S c x y) (yx : Solo G S c y x)
    (wz : Solo G S c w z) (zw : Solo G S c z w)
    (xw : G.Adj x w) (wy : w ≠ y) : False := by
  have nw := triangle k hx hy hw xy.1 xw
  have zx : z ≠ x := fun e => wy (unique_in k h hx hw hy (e ▸ wz) yx)
  have zy : z ≠ y := fun e => nw (e ▸ zw.1)
  have cy := h.1 _ hx _ hy xy.1
  have cw := h.1 _ hx _ hw xw
  have d := h.1 _ hw _ hz wz.1
  have yw : c y ≠ c w := fun e => wy (xy.2 w hw xw e.symm)
  have zx' : c z ≠ c x := fun e => zx (wz.2 x hx xw.symm e.symm).symm
  have cz : c z = c y :=
    ((palette3 cy cw yw (c z)).resolve_left zx').resolve_right (Ne.symm d)
  obtain ⟨f,hf,fx,_,out⟩ := flip h hx hy xy yx
  obtain ⟨t,ht,st⟩ := cubic_in k hf hz
  have fz := out z zx zy
  have tw : t ≠ w := by
    intro e
    subst t
    exact zx (st.2 x hx xw.symm (fx.trans (cz.symm.trans fz.symm))).symm
  have ct : c t = c x := by
    have ty : c t ≠ c y := fun e => h.1 _ ht _ hz st.1 (e.trans cz.symm)
    have wt : c t ≠ c w := fun e => tw (zw.2 _ ht st.1.symm e)
    exact ((palette3 cy cw yw (c t)).resolve_right (not_or.mpr ⟨ty,wt⟩))
  have tx : t ≠ x := fun e => triangle k hw hx hz xw.symm wz.1 (e ▸ st.1)
  have old : Solo G S c t z := by
    refine ⟨st.1,fun u hu eu eq => st.2 _ hu eu ?_⟩
    have ux : u ≠ x := fun e => cy ((congrArg c e.symm).trans (eq.trans cz))
    have uy : u ≠ y := by
      intro e
      subst u
      exact tx (yx.2 t ht eu.symm ct)
    rw [out _ ux uy,fz,eq]
  exact tw (unique_in k h hz ht hw old wz)

lemma no_mutual (k : Core G S 3) (h : Equal G S c) (hx : x ∈ S) (hy : y ∈ S)
    (xy : Solo G S c x y) (yx : Solo G S c y x) : False := by
  obtain ⟨w,hw,_,_,xw,_,_,_,wy',_⟩ := cubic k h hx hy xy
  have wy : w ≠ y := fun e => wy' (congrArg c e)
  have nwy := triangle k hx hy hw xy.1 xw
  obtain ⟨z,hz,zw⟩ := cubic_in k h hw
  have zx : z ≠ x := by
    intro eq
    subst z
    have le : (Outs G S c x).card ≤ 1 := by rw [(degrees k h hx).2.1]
    exact wy (Finset.card_le_one.mp le _ (outs_mem.mpr ⟨hw,zw⟩) _
      (outs_mem.mpr ⟨hy,xy⟩))
  have zy : z ≠ y := fun e => nwy (e ▸ zw.1)
  have a := h.1 _ hx _ hy xy.1
  have b := h.1 _ hx _ hw xw
  have side : ∀ t ∈ S, G.Adj w t → t ≠ x → t ≠ z → c t ≠ c z := by
    intro t ht et tx tz eq
    have so : Solo G S c w x := by
      have cx : c x ≠ c z := by
        intro q
        have inj := unique_rest h k.no k.cap hw (adj_in.mpr ⟨et,ht⟩)
          (adj_in.mpr ⟨zw.1.symm,hz⟩) tz eq
        exact zx (inj (Finset.mem_erase.mpr ⟨Ne.symm tz,adj_in.mpr ⟨zw.1.symm,hz⟩⟩)
          (Finset.mem_erase.mpr ⟨Ne.symm tx,adj_in.mpr ⟨xw.symm,hx⟩⟩) q.symm)
      exact (one_of_two k h hw hx hz xw.symm zw.1.symm (Ne.symm zx) cx).resolve_right
        (fun sz => tz (sz.2 _ ht et eq))
    exact wy (unique_in k h hx hw hy so yx)
  by_cases cz : c z = c y
  · have wz : Solo G S c w z := by
      refine ⟨zw.1.symm,fun t ht et e => ?_⟩
      by_contra tn
      exact side t ht et (fun q => a ((congrArg c q.symm).trans (e.trans cz))) tn e
    exact no_two_mutual k h hx hy hw hz xy yx wz zw xw wy
  obtain ⟨f,hf,fx,fy,out⟩ := flip h hx hy xy yx
  have fw := out w (Ne.symm xw.ne) wy
  have fz := out z zx zy
  have zw' : Solo G S f z w := by
    refine ⟨zw.1,fun t ht e eq => zw.2 _ ht e ?_⟩
    have tx : t ≠ x := fun q => wy' (fw.symm.trans (eq.symm.trans ((congrArg f q).trans fx)))
    have ty : t ≠ y := fun q => b (fy.symm.trans ((congrArg f q.symm).trans (eq.trans fw)))
    rw [← out _ tx ty,eq,fw]
  have wz' : Solo G S f w z := by
    refine ⟨zw.1.symm,fun t ht et eq => ?_⟩
    have tx : t ≠ x := fun q => cz (fz.symm.trans (eq.symm.trans ((congrArg f q).trans fx)))
    have ty : t ≠ y := fun q => nwy (q ▸ et.symm)
    by_contra tn
    exact side t ht et tx tn ((out _ tx ty).symm.trans (eq.trans fz))
  have xy' : Solo G S f x y := by
    refine ⟨xy.1,fun t ht et eq => ?_⟩
    by_contra ty
    exact h.1 _ ht _ hx et.symm ((out _ (Ne.symm et.ne) ty).symm.trans (eq.trans fy))
  have yx' : Solo G S f y x := by
    refine ⟨yx.1,fun t ht et eq => ?_⟩
    by_contra tx
    exact h.1 _ ht _ hy et.symm ((out _ tx (Ne.symm et.ne)).symm.trans (eq.trans fx))
  exact no_two_mutual k hf hx hy hw hz xy' yx' wz' zw' xw wy

lemma cubic_step (k : Core G S 3) (h : Equal G S c) (hx : x ∈ S) (hu : u ∈ S)
    (xu : Solo G S c x u) :
    ∃ v ∈ S, v ≠ x ∧ G.Adj u v ∧ c v = c x := by
  by_contra! hn
  exact no_mutual k h hx hu xu ⟨xu.1.symm,fun t ht e q => by
    by_contra ne
    exact hn _ ht ne e q⟩

lemma cubic_path (k : Core G S 3) (h : Equal G S c) (hx : x ∈ S) (hu : u ∈ S)
    (hv : v ∈ S) (xu : Solo G S c x u) (uv : G.Adj u v) (vx : v ≠ x)
    (e : c v = c x) :
    ∃ y ∈ S, y ≠ u ∧ Solo G S c y v ∧ c y = c u := by
  obtain ⟨y,hy,yv⟩ := cubic_in k h hv
  have yu : y ≠ u := by
    intro a; subst y; exact vx (yv.2 _ hx xu.1.symm e.symm).symm
  have eq : c y = c u := by
    by_contra ne
    have vu := (one_of_two k h hv hy hu yv.1.symm uv.symm yu ne).resolve_left
      (no_mutual k h hy hv yv)
    exact vx (unique_in k h hu hv hx vu xu)
  exact ⟨y,hy,yu,yv,eq⟩

lemma cubic_unique (k : Core G S 3) (h : Equal G S c) (hx : x ∈ S) (hu : u ∈ S)
    (hv : v ∈ S) (xu : G.Adj x u) (xv : G.Adj x v) (vu : v ≠ u) (e : c v = c u)
    (w : V) (hw : w ∈ S) (xw : G.Adj x w) (cw : c w = c u) : w = u ∨ w = v := by
  by_cases wu : w = u
  · exact Or.inl wu
  have inj := unique_rest h k.no k.cap hx (adj_in.mpr ⟨xu,hu⟩)
    (adj_in.mpr ⟨xv,hv⟩) (Ne.symm vu) e.symm
  exact Or.inr (inj (Finset.mem_erase.mpr ⟨wu,adj_in.mpr ⟨xw,hw⟩⟩)
    (Finset.mem_erase.mpr ⟨vu,adj_in.mpr ⟨xv,hv⟩⟩) (cw.trans e.symm))

-- Swap the colors of x,u,v,y along their two-colored path. The
-- incoming neighbor a must still see the old color of x after the swap.
lemma path_cross (k : Core G S 3) (h : Equal G S c)
    (hx : x ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hy : y ∈ S) (ha : a ∈ S)
    (xu : Solo G S c x u) (uv : G.Adj u v) (yv : Solo G S c y v)
    (vx : v ≠ x) (yu : y ≠ u) (ev : c v = c x) (ey : c y = c u)
    (ax : Solo G S c a x) : G.Adj a y := by
  let P := ({x,u,v,y} : Finset V)
  let p := Equiv.swap (c x) (c u)
  have sub : P ⊆ S := by simp [P,Finset.insert_subset_iff,hx,hu,hv,hy]
  have px : p (c x) = c u := Equiv.swap_apply_left _ _
  have pu : p (c u) = c x := Equiv.swap_apply_right _ _
  have pv := (congrArg p ev).trans px
  have py := (congrArg p ey).trans pu
  have xp : x ∈ P := Finset.mem_insert_self _ _
  have up : u ∈ P := by simp [P]
  have vp : v ∈ P := by simp [P]
  have yp : y ∈ P := by simp [P]
  have fit : ∀ z ∈ P, ∀ w ∈ S \ P, G.Adj z w → p (c z) ≠ c w := by
    intro z hz w hw zw e
    obtain ⟨ws,wn⟩ := Finset.mem_sdiff.mp hw
    apply wn
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · rw [xu.2 _ ws zw (e.symm.trans px)]; exact up
    · rcases cubic_unique k h hu hx hv xu.1.symm uv vx ev _ ws zw (e.symm.trans pu) with rfl|rfl
      · exact xp
      exact vp
    · rcases cubic_unique k h hv hu hy uv.symm yv.1.symm yu ey _ ws zw (e.symm.trans pv) with rfl|rfl
      · exact up
      exact yp
    rw [yv.2 _ ws zw (e.symm.trans (py.trans ev.symm))]
    exact vp
  let g := fun z => p (c z)
  have xy : x ≠ y := fun q => h.1 _ hx _ hu xu.1 ((congrArg c q).trans ey)
  have mg : mass P g = mass P c := by
    funext i
    have nx : x ∉ ({u,v,y} : Finset V) := by simp [xu.1.ne,Ne.symm vx,xy]
    have nu : u ∉ ({v,y} : Finset V) := by simp [uv.ne,Ne.symm yu]
    have nv : v ∉ ({y} : Finset V) := by simp [Ne.symm yv.1.ne]
    unfold P
    rw [mass_insert nx,mass_insert nu,mass_insert nv,mass_insert nx,mass_insert nu,mass_insert nv]
    rw [mass_single,mass_single]
    unfold g
    rw [px,pu,pv,py,ey,ev]
    omega
  obtain ⟨f,hf,mf,inside,out⟩ := glue (away S P) (G := G) (c := g)
    (fun z hz w hw e => p.injective.ne (h.1 z (sub hz) w (sub hw) e))
    (part_sub h.1 Finset.sdiff_subset) fit
  rw [sdiff_join sub] at hf mf
  have eq : mass S f = mass S c := by
    funext i
    rw [mf,mg,← mass_add (away S P),sdiff_join sub]
  have fl : Equal G S f := ⟨hf,by rw [eq]; exact h.2⟩
  have na : a ≠ u := fun q => no_mutual k h hx hu xu (q ▸ ax)
  have au : c a ≠ c u := fun q => na (xu.2 _ ha ax.1.symm q)
  have ac := h.1 _ ha _ hx ax.1
  have ap : a ∉ P := by
    simp only [P,Finset.mem_insert,Finset.mem_singleton]
    rintro (q|q|q|q)
    · exact ax.1.ne q
    · exact na q
    · exact ac ((congrArg c q).trans ev)
    exact au ((congrArg c q).trans ey)
  obtain ⟨w,hw,aw,cw⟩ := seen fl k.no ha (c x) (by
    rw [out a (Finset.mem_sdiff.mpr ⟨ha,ap⟩)]; exact ac)
  have wp : w ∈ P := by
    by_contra wn
    rw [out w (Finset.mem_sdiff.mpr ⟨hw,wn⟩)] at cw
    exact wn (by rw [ax.2 _ hw aw cw]; exact xp)
  rw [inside _ wp] at cw
  unfold g at cw
  simp only [P,Finset.mem_insert,Finset.mem_singleton] at wp
  rcases wp with rfl|rfl|rfl|rfl
  · exact (h.1 _ hx _ hu xu.1 (cw.symm.trans px)).elim
  · exact (triangle k hx ha hu ax.1.symm xu.1 aw).elim
  · exact (h.1 _ hx _ hu xu.1 (cw.symm.trans pv)).elim
  exact aw

lemma path_ends (k : Core G S 3) (h : Equal G S c)
    (hx : x ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (xu : Solo G S c x u) (uv : G.Adj u v) (vx : v ≠ x) (ev : c v = c x) :
    ∃ y ∈ S, y ≠ u ∧ G.Adj v y ∧ ∀ z ∈ S, G.Adj x z → z ≠ u → G.Adj y z := by
  obtain ⟨y,hy,yu,yv,ey⟩ := cubic_path k h hx hu hv xu uv vx ev
  obtain ⟨a,ha,ax⟩ := cubic_in k h hx
  obtain ⟨b,hb,by'⟩ := cubic_in k h hy
  have ay := path_cross k h hx hu hv hy ha xu uv yv vx yu ev ey ax
  have bx := path_cross k h hy hv hu hx hb yv uv.symm xu (Ne.symm yu) (Ne.symm vx)
    ey.symm ev.symm by'
  have ab : a ≠ b := by
    intro q
    subst b
    have le : (Outs G S c a).card ≤ 1 := by rw [(degrees k h ha).2.1]
    have e := Finset.card_le_one.mp le _ (outs_mem.mpr ⟨hx,ax⟩) _
      (outs_mem.mpr ⟨hy,by'⟩)
    exact h.1 _ hx _ hu xu.1 ((congrArg c e).trans ey)
  have au : a ≠ u := fun q => no_mutual k h hx hu xu (q ▸ ax)
  have bu : b ≠ u := fun q => h.1 _ hb _ hy by'.1 ((congrArg c q).trans ey.symm)
  have eq : ({u,a,b} : Finset V) = N_in G S x := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset (adj_in.mpr ⟨xu.1,hu⟩)
      (Finset.insert_subset (adj_in.mpr ⟨ax.1.symm,ha⟩)
        (Finset.singleton_subset_iff.mpr (adj_in.mpr ⟨bx.symm,hb⟩)))) ?_
    have d := (degrees k h hx).2.2
    unfold degIn at d
    exact le_of_eq (d.trans
      (Finset.card_triple_eq_three_iff.mpr ⟨Ne.symm au,Ne.symm bu,ab⟩).symm)
  refine ⟨y,hy,yu,yv.1.symm,fun z hz e ne => ?_⟩
  have m : z ∈ N_in G S x := adj_in.mpr ⟨e,hz⟩
  rw [← eq] at m
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m.resolve_left ne with rfl|rfl
  · exact ay.symm
  exact by'.1.symm

lemma cubic_false (k : Core G S 3) (h : Equal G S c) (hn : S.Nonempty) : False := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨u,hu,xu⟩ := cubic_out k h hx
  obtain ⟨v,hv,vx,uv,ev⟩ := cubic_step k h hx hu xu
  obtain ⟨y,hy,_,vy,all⟩ := path_ends k h hx hu hv xu uv vx ev
  obtain ⟨a,ha,ax⟩ := cubic_in k h hx
  have au : a ≠ u := fun q => no_mutual k h hx hu xu (q ▸ ax)
  obtain ⟨b,hb,ba,bx,eb⟩ := cubic_step k h ha hx ax
  have bu : b ≠ u := fun q => au (xu.2 a ha ax.1.symm (eb.symm.trans (congrArg c q)))
  have ya := all a ha ax.1.symm au
  have yb := all b hb bx bu
  obtain ⟨t,ht,_,bt,all'⟩ := path_ends k h ha hx hb ax bx ba eb
  have yx : y ≠ x := fun q => h.1 _ hv _ hy vy (ev.trans (congrArg c q.symm))
  exact triangle k hb ht hy bt yb.symm (all' y hy ya.symm yx)

end
end KKOre.Full
