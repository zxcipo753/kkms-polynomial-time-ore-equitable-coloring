module

public import KKOre.Sequence

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section

set_option maxHeartbeats 2200000
universe u
variable {V : Type u} {G : SimpleGraph V} {r b s : ℕ}
  {S T U Q I P : Finset V} {x : V}

lemma rainbow_mass {c : V → Fin r} (hc : Set.InjOn c (Q : Set V)) (sz : Q.card = r)
    (i : Fin r) : mass Q c i = 1 := by
  have all : Q.image c = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_image_of_injOn hc,sz]; simp)
  obtain ⟨x,hx,h⟩ := Finset.mem_image.mp (all.symm ▸ Finset.mem_univ i : i ∈ Q.image c)
  exact Finset.card_eq_one.mpr ⟨x,Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr ⟨hx,h⟩,fun _ hv =>
      hc (Finset.mem_filter.mp hv).1 hx ((Finset.mem_filter.mp hv).2.trans h.symm)⟩⟩

lemma rainbow_extend (hr : 0 < r) (sz : Q.card = r) (sub : Q ⊆ S)
    {c : V → Fin r} (hp : Part G (S \ Q) c)
    (one : ∀ y ∈ Q, ∀ u ∈ S \ Q, ∀ v ∈ S \ Q, G.Adj y u → G.Adj y v → u = v)
    (free : ∀ i, ∃ y ∈ Q, ∀ v ∈ S \ Q, G.Adj y v → c v ≠ i) :
    ∃ f : V → Fin r, Part G S f ∧ ∀ i, mass S f i = mass (S \ Q) c i + 1 := by
  let L := fun y => Finset.univ.filter (fun i => ∀ v ∈ S \ Q, G.Adj y v → c v ≠ i)
  have hall : ∀ A ⊆ Q, A.card ≤ (A.biUnion L).card := by
    intro A ha
    by_cases h : A = Q
    · subst A
      have cnt : Q.card = (Finset.univ : Finset (Fin r)).card := by simp [sz]
      rw [cnt]
      apply Finset.card_le_card
      intro i _
      obtain ⟨y,hy,hi⟩ := free i
      exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    by_cases hn : A.Nonempty
    · obtain ⟨y,hy⟩ := hn
      have small : ((L y)ᶜ).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro i hi j hj
        simp only [L,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
        push Not at hi hj
        obtain ⟨u,hu,eu,ci⟩ := hi
        obtain ⟨v,hv,ev,cj⟩ := hj
        exact ci.symm.trans ((congrArg c (one _ (ha hy) u hu v hv eu ev)).trans cj)
      have lt : A.card < Q.card := Finset.card_lt_card ⟨ha,fun h' => h (Finset.Subset.antisymm ha h')⟩
      have ct := Finset.card_add_card_compl (L y)
      rw [Fintype.card_fin] at ct
      exact le_trans (by omega : A.card ≤ (L y).card)
        (Finset.card_le_card fun _ hm => Finset.mem_biUnion.mpr ⟨y,hy,hm⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
    exact Nat.zero_le _
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨a,inj,fit⟩ := hall_on Q L (by convert hall)
  obtain ⟨f,hf,szf,_⟩ := glue (away S Q) (c := a)
    (fun _ hu _ hv e he => e.ne (inj hu hv he)) hp
    (fun y hy v hv e => Ne.symm ((Finset.mem_filter.mp (fit y hy)).2 v hv e))
  rw [sdiff_join sub] at hf szf
  exact ⟨f,hf,fun i => by rw [szf,rainbow_mass inj sz,Nat.add_comm]⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma deg_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    degIn G S v ≤ G.degree v :=
  (deg_mono (Finset.subset_univ S) v).trans (deg_all G v).le

lemma deg_lt {v : V} (h : v ∈ S) : degIn G S v < S.card := by
  have sub : N_in G S v ⊆ S.erase v := fun _ hy =>
    Finset.mem_erase.mpr ⟨Ne.symm (adj_in.mp hy).1.ne,(adj_in.mp hy).2⟩
  exact (Finset.card_le_card sub).trans_lt (Finset.card_lt_card (Finset.erase_ssubset h))

lemma cost_one (hx : x ∈ S) (hy : x ∉ T) (ht : T ⊆ S) {v : V}
    (adj : G.Adj v x) : degIn G T v + 1 ≤ degIn G S v := by
  have sub : T ⊆ S.erase x := fun _ h => Finset.mem_erase.mpr ⟨fun a => hy (a ▸ h),ht h⟩
  rw [← deg_drop hx adj]
  exact Nat.add_le_add_right (deg_mono sub v) _

lemma degree_low (ds : DS G r) (h : r < S.card) :
    ∃ y ∈ S, G.degree y < r := by
  by_contra! hn
  exact h.not_ge ((high_count hn).trans ds.2)

lemma extend_r_clique (hr : 3 ≤ r) (ds : DS G r) (_high : r < G.degree x)
    (other : ∀ v, v ≠ x → G.degree v ≤ r) (sub : Q ⊆ S) (nx : x ∉ Q)
    (cl : G.IsNClique r Q) (good : Good G (S \ Q) r) : Good G S r := by
  obtain ⟨c,hc,sz⟩ := good
  have bd : ∀ y ∈ Q, degIn G (S \ Q) y + (r-1) ≤ G.degree y := by
    intro y hy
    have a := deg_split (G := G) sub y
    have := deg_clique (G := G) cl.isClique hy
    have := cl.card_eq
    have := deg_le G S y
    omega
  obtain ⟨y,hy,ly⟩ := degree_low ds (S := insert x Q)
    (by rw [Finset.card_insert_of_notMem nx,cl.card_eq]; omega)
  have yq := (Finset.mem_insert.mp hy).resolve_left (by intro h; subst y; omega)
  have fr : ∀ v ∈ S \ Q, ¬ G.Adj y v := by
    intro v hv e
    have pos : 0 < degIn G (S \ Q) y := Finset.card_pos.mpr ⟨v,adj_in.mpr ⟨e,hv⟩⟩
    have := bd y yq
    omega
  have one : ∀ z ∈ Q, ∀ u ∈ S \ Q, ∀ v ∈ S \ Q, G.Adj z u → G.Adj z v → u = v := by
    intro z hz u hu v hv eu ev
    have := bd z hz
    have := other z (fun h => nx (h ▸ hz))
    have le : (N_in G (S \ Q) z).card ≤ 1 := by change degIn G _ _ ≤ 1; omega
    exact Finset.card_le_one.mp le _ (adj_in.mpr ⟨eu,hu⟩) _ (adj_in.mpr ⟨ev,hv⟩)
  obtain ⟨f,hf,mf⟩ := rainbow_extend (by omega) cl.card_eq sub hc one
    (fun _ => ⟨y,yq,fun _ hv e => (fr _ hv e).elim⟩)
  exact ⟨f,hf,fun i j => by rw [mf,mf]; have := sz i j; omega⟩

def outside (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (x : V) :=
  Finset.univ.filter fun v => v ≠ x ∧ ¬ G.Adj x v ∧ G.degree v = r

lemma sparse_color (ds : DS G r) (hr : 3 ≤ r) (T : Finset V) :
    ∃ c : V → Fin r, Part G T c := by
  apply greedy (by omega)
  intro A _ ha
  by_cases h : r < A.card
  · obtain ⟨v,hv,lt⟩ := degree_low ds h
    exact ⟨v,hv,(deg_le _ _ _).trans_lt lt⟩
  obtain ⟨v,hv⟩ := ha
  exact ⟨v,hv,(deg_lt (G := G) hv).trans_le (by omega)⟩

lemma cover_high (other : ∀ v, v ≠ x → G.degree v ≤ r)
    (tdef : T = (S.erase x) \ G.neighborFinset x) (hi : MaxInd G T I) :
    ∃ P ⊆ I, P.card ≤ (outside G r x).card ∧
      ∀ v ∈ S \ insert x P, degIn G (S \ insert x P) v ≤ r-1 := by
  let K := T.filter fun v => G.degree v = r
  have sub : K ⊆ outside G r x := by
    intro v hv
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hv
    rw [tdef] at h
    obtain ⟨h',n⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_erase.mp h').1,
      fun a => n ((G.mem_neighborFinset x v).mpr a),e⟩
  obtain ⟨P,pi,le,hit⟩ := representatives K I (fun v y => v = y ∨ G.Adj v y)
    (fun _ h => dominates hi (Finset.mem_filter.mp h).1)
  refine ⟨P,pi,le.trans (Finset.card_le_card sub),fun v hv => ?_⟩
  obtain ⟨vs,vn⟩ := Finset.mem_sdiff.mp hv
  have vx : v ≠ x := fun e => vn (Finset.mem_insert.mpr (Or.inl e))
  have limit := other _ vx
  have drop : ∀ y ∈ insert x P, G.Adj v y → degIn G (S \ insert x P) v ≤ r-1 := by
    intro y hy e
    have h := cost_one (Finset.mem_univ y)
      (T := S \ insert x P) (fun h => (Finset.mem_sdiff.mp h).2 hy)
      (Finset.subset_univ _) e
    rw [deg_all] at h
    omega
  by_cases adj : G.Adj x v
  · exact drop x (Finset.mem_insert_self _ _) adj.symm
  by_cases eq : G.degree v = r
  · have vt : v ∈ T := by
      rw [tdef]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨vx,vs⟩,fun h => adj
        ((G.mem_neighborFinset x v).mp h)⟩
    obtain ⟨y,hy,a⟩ := hit v (Finset.mem_filter.mpr ⟨vt,eq⟩)
    exact drop y (Finset.mem_insert_of_mem hy)
      (a.resolve_left (fun e => vn (Finset.mem_insert_of_mem (e.symm ▸ hy))))
  have := deg_le G (S \ insert x P) v
  omega

lemma regular_blocks (hb : 2 ≤ b) (bd : ∀ v ∈ U, degIn G U v ≤ b)
    (free : ∀ Q ⊆ U, ¬ G.IsNClique (b+1) Q) :
    ∀ D ∈ blocks G U b, 2*b ≤ D.card ∧ ∀ y ∈ D, degIn G D y = b := by
  have ho : Ore G U b := fun v hv y hy _ => by have := bd _ hv; have := bd _ hy; omega
  intro D hD
  have sub := (in_blocks.mp hD).1
  rcases bad_kind (by omega) ho hD with cl | ⟨_,bi⟩ | ⟨e,h,reg⟩
  · exact (free D sub cl).elim
  · have sz := bi_card bi
    rw [show Fintype.card (D : Set V) = D.card by convert Fintype.card_coe D] at sz
    refine ⟨sz.ge,?_⟩
    rcases bi_side_on bi with reg | ⟨A,ad,ap,lt,ha⟩
    · exact reg
    obtain ⟨v,hv⟩ := Finset.card_pos.mp ap
    have := (deg_mono (G := G) sub v).trans (bd v (sub (ad hv)))
    have := ha v hv
    omega
  subst b
  exact ⟨by omega,reg⟩

lemma block_budget (hr : 3 ≤ r) (br : b+1 = r) (ds : DS G r)
    (high : r < degIn G S x) (sz : S.card ≤ r*s)
    (ks : 2*(outside G r x).card ≤ s) (pk : P.card ≤ (outside G r x).card)
    (u : U = S \ insert x P) (sub : insert x P ⊆ S) (nx : x ∉ P)
    (miss : ∀ v ∈ P, ¬ G.Adj x v) (ho : Ore G U b)
    (reg : ∀ D ∈ blocks G U b, 2*b ≤ D.card ∧ ∀ v ∈ D, degIn G D v = b) :
    P.card + (blocks G U b).card < s := by
  let F := blocks G U b
  let M := F.biUnion id
  let N := N_in G S x
  let K := outside G r x
  have ms : M ⊆ U := by
    intro v hv
    obtain ⟨D,hd,hdv⟩ := Finset.mem_biUnion.mp hv
    exact (in_blocks.mp hd).1 hdv
  have ns : N ⊆ U := by
    intro v hv
    obtain ⟨e,vs⟩ := adj_in.mp hv
    rw [u]
    refine Finset.mem_sdiff.mpr ⟨vs,fun h => ?_⟩
    rcases Finset.mem_insert.mp h with h'|h'
    · exact e.ne (Eq.symm h')
    exact miss v h' e
  have lower : F.card*(2*b) ≤ M.card := blocks_bound (by omega) ho F
    (fun _ h => h) (fun D hd _ hv => Finset.mem_biUnion.mpr ⟨D,hd,hv⟩)
    (fun _ h => (reg _ h).1)
  have hhigh : ∀ v ∈ insert x (K ∪ (M ∩ N)), r ≤ G.degree v := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv'
    · exact high.le.trans (deg_le _ _ _)
    rcases Finset.mem_union.mp hv' with k|h
    · exact (Finset.mem_filter.mp k).2.2.2.ge
    obtain ⟨vm,vn⟩ := Finset.mem_inter.mp h
    obtain ⟨D,hD,vd⟩ := Finset.mem_biUnion.mp vm
    have xd : x ∉ D := fun a => by
      have xu := (in_blocks.mp hD).1 a
      rw [u] at xu
      exact (Finset.mem_sdiff.mp xu).2 (Finset.mem_insert_self _ _)
    have le := cost_one (Finset.mem_univ _) xd (Finset.subset_univ _)
      (adj_in.mp vn).1.symm
    rw [deg_all,(reg D hD).2 v vd,br] at le
    exact le
  have notx : x ∉ K ∪ (M ∩ N) := by
    intro h
    rcases Finset.mem_union.mp h with h'|h'
    · exact (Finset.mem_filter.mp h').2.1 rfl
    exact (adj_in.mp (Finset.mem_inter.mp h').2).1.ne rfl
  have d : Disjoint K (M ∩ N) := Finset.disjoint_left.mpr fun _ hk hn =>
    (Finset.mem_filter.mp hk).2.2.1 (adj_in.mp (Finset.mem_inter.mp hn).2).1
  have hd := (high_count hhigh).trans ds.2
  rw [Finset.card_insert_of_notMem notx,Finset.card_union_of_disjoint d] at hd
  have mu := Finset.card_le_card (Finset.union_subset ms ns)
  have total := Finset.card_union_add_card_inter M N
  have cu : U.card+(P.card+1) = S.card := by
    rw [u,← Finset.card_insert_of_notMem nx,Finset.card_sdiff_add_card_eq_card sub]
  change r < N.card at high
  change 2*K.card ≤ s at ks
  change P.card ≤ K.card at pk
  change P.card + F.card < s
  by_contra! bad
  have h : (b+1)*s ≥ (2*b)*F.card + P.card + K.card + 3 := by
    rw [br,Nat.mul_comm (2*b)]
    omega
  have h1 : 2*P.card ≤ s := by omega
  obtain ⟨d',hd'⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
  subst b
  nlinarith [Nat.mul_le_mul_left (2*(1+d')) bad, Nat.mul_le_mul_left d' h1]

lemma select_first (hr : 3 ≤ r) (ds : DS G r)
    (other : ∀ v, v ≠ x → G.degree v ≤ r) (hx : x ∈ S)
    (high : r < degIn G S x) (br : b+1 = r)
    (free : ∀ Q ⊆ S.erase x, ¬ G.IsNClique r Q)
    (sz : S.card ≤ r*s) (ks : 2*(outside G r x).card ≤ s)
    (pos : 2 ≤ s) (lo : r*(s-1) < S.card) :
    ∃ A ⊆ S, Independent G A ∧ (s-1 ≤ A.card ∧ A.card ≤ s) ∧
      b*(s-1) ≤ (S \ A).card ∧ (S \ A).card ≤ b*s ∧
      Ore G (S \ A) b ∧ ∀ D, D ∉ blocks G (S \ A) b := by
  let T := (S.erase x) \ G.neighborFinset x
  obtain ⟨I,hi⟩ := max_ind G T
  obtain ⟨f,hf⟩ := sparse_color ds hr T
  have it := max_ind_size hi hf
  have lb := Finset.card_le_card_sdiff_add_card (s := S.erase x) (t := G.neighborFinset x)
  rw [Finset.card_erase_of_mem hx,card_neighborFinset_eq_degree] at lb
  change S.card-1 ≤ T.card + G.degree x at lb
  have mx := ds_bound ds hr x
  have big : s-2 ≤ I.card := by
    by_contra! h
    have le := Nat.mul_le_mul_left r (show I.card+2 ≤ s-1 by omega)
    rw [mul_add,mul_two] at le
    omega
  have full : S.card = r*s → s-1 ≤ I.card := by
    intro he
    by_contra! h
    have le := Nat.mul_le_mul_left r (show I.card+2 ≤ s by omega)
    rw [mul_add,mul_two] at le
    omega
  obtain ⟨P,pi,pk,bd⟩ := cover_high other (S := S) (T := T) rfl hi
  let U := S \ insert x P
  have iss : I ⊆ S.erase x := hi.1.trans Finset.sdiff_subset
  have nx : x ∉ I := fun h => (Finset.mem_erase.mp (iss h)).1 rfl
  have sub : insert x P ⊆ S :=
    Finset.insert_subset hx ((pi.trans iss).trans (Finset.erase_subset _ _))
  have miss : ∀ v ∈ I, ¬ G.Adj x v := fun v hv e =>
    (Finset.mem_sdiff.mp (hi.1 hv)).2 ((G.mem_neighborFinset x v).mpr e)
  have us : U ⊆ S.erase x := by
    intro v hv
    obtain ⟨vs,hn⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_erase.mpr ⟨fun e => hn (Finset.mem_insert.mpr (Or.inl e)),vs⟩
  have bd' : ∀ v ∈ U, degIn G U v ≤ b := fun v h => by
    have : degIn G U v ≤ r-1 := bd v h
    omega
  have ho : Ore G U b := fun v hv y hy _ => by have := bd' _ hv; have := bd' _ hy; omega
  have reg := regular_blocks (by omega) bd' (fun Q hq => by rw [br]; exact free Q (hq.trans us))
  have budget := block_budget (P := P) hr br ds high sz ks pk (U := U) rfl sub
    (fun h => nx (pi h)) (fun v hv => miss v (pi hv)) ho reg
  have meet : ∀ D ∈ blocks G U b, ∃ v ∈ I, v ∈ D := by
    intro D hd
    have du := (in_blocks.mp hd).1
    have rd := reg D hd
    obtain ⟨v,hv,low⟩ := degree_low ds (S := insert x D) (by
      have n : x ∉ D := fun h => (Finset.mem_erase.mp (us (du h))).1 rfl
      rw [Finset.card_insert_of_notMem n]; omega)
    have vd := (Finset.mem_insert.mp hv).resolve_left (by
      intro he
      subst v
      have := deg_le G S x
      omega)
    have inD : ∀ y, G.Adj v y → y ∈ D := by
      intro y e
      by_contra hn
      have a := cost_one (Finset.mem_univ y) hn (Finset.subset_univ _) e
      rw [deg_all,rd.2 v vd] at a
      omega
    have vt : v ∈ T := Finset.mem_sdiff.mpr ⟨us (du vd),fun h =>
      (Finset.mem_erase.mp (us (du (inD x ((G.mem_neighborFinset x v).mp h).symm)))).1 rfl⟩
    obtain ⟨y,hy,h⟩ := dominates hi vt
    exact ⟨y,hy,h.elim (fun he => he ▸ vd) (inD y)⟩
  obtain ⟨L,li,lm,hl⟩ := representatives (blocks G U b) I (fun D y => y ∈ D) meet
  let k := min (s-1) I.card
  have pm : (P ∪ L).card ≤ k := le_min
    ((Finset.card_union_le _ _).trans (by omega))
    (Finset.card_le_card (Finset.union_subset pi li))
  obtain ⟨J,pj,ji,cj⟩ := Finset.exists_subsuperset_card_eq (Finset.union_subset pi li) pm
    (min_le_right _ _)
  let A := insert x J
  have ca : A.card = k+1 := by
    unfold A
    rw [Finset.card_insert_of_notMem (fun h => nx (ji h)),cj]
  have as' : A ⊆ S := Finset.insert_subset hx ((ji.trans iss).trans (Finset.erase_subset _ _))
  have su : S \ A ⊆ U := by
    apply Finset.sdiff_subset_sdiff (fun _ h => h)
    exact Finset.insert_subset (Finset.mem_insert_self _ _)
      (fun _ h => Finset.mem_insert_of_mem (pj (Finset.mem_union_left _ h)))
  have size : s-1 ≤ A.card ∧ A.card ≤ s := by unfold k at ca; omega
  refine ⟨A,as',?_,size,?_,?_,ore_sub ho su,?_⟩
  · intro v hv y hy e
    rcases Finset.mem_insert.mp hv with rfl|h <;> rcases Finset.mem_insert.mp hy with rfl|h'
    · exact e.ne rfl
    · exact miss y (ji h') e
    · exact miss v (ji h) e.symm
    exact hi.2.1 v (ji h) y (ji h') e
  · rw [Finset.card_sdiff_of_subset as']
    rw [← br,add_mul,one_mul] at lo
    omega
  · rw [Finset.card_sdiff_of_subset as']
    by_cases eq : S.card = r*s
    · have := full eq
      have a : A.card = s := by unfold k at ca; omega
      rw [← br,add_mul,one_mul] at eq
      omega
    have lt : S.card < r*s := by omega
    rw [← br,add_mul,one_mul] at lt
    omega
  intro D hd
  obtain ⟨ds',bad⟩ := in_blocks.mp hd
  obtain ⟨v,hv,vd⟩ := hl D (in_blocks.mpr ⟨ds'.trans su,bad⟩)
  exact (Finset.mem_sdiff.mp (ds' vd)).2
    (Finset.mem_insert_of_mem (pj (Finset.mem_union_right _ hv)))

lemma clsw_ind (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hr : 3 ≤ r) (ds : DS G r)
    (other : ∀ v, v ≠ x → G.degree v ≤ r) (hx : x ∈ S)
    (test : (outside G r x).card ≤ 1 ∨
      (2*(outside G r x).card ≤ (S.card+r-1)/r ∧
       ∀ Q ⊆ S.erase x, ¬ G.IsNClique r Q)) : Good G S r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases high : r < degIn G S x
    case neg =>
      have lim : ∀ v ∈ S, degIn G S v ≤ r := by
        intro v _
        by_cases e : v = x
        · subst v; omega
        exact (deg_le G S v).trans (other _ e)
      exact ds_ore kk hr ds (fun v hv y hy _ => by have := lim _ hv; have := lim _ hy; omega)
    by_cases free : ∀ Q ⊆ S.erase x, ¬ G.IsNClique r Q
    case neg =>
      push Not at free
      obtain ⟨Q,hQ,cl⟩ := free
      have sub := hQ.trans (Finset.erase_subset _ _)
      have nx : x ∉ Q := fun h => (Finset.mem_erase.mp (hQ h)).1 rfl
      have lt : S \ Q ⊂ S := by
        obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < Q.card by rw [cl.card_eq]; omega)
        exact ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp (h (sub hv))).2 hv⟩
      have small := test.resolve_right (fun h => h.2 Q hQ cl)
      exact extend_r_clique hr ds (high.trans_le (deg_le _ _ _)) other sub nx cl
        (ih _ lt (Finset.mem_sdiff.mpr ⟨hx,nx⟩) (Or.inl small))
    let s := (S.card+r-1)/r
    have lt : r < S.card := high.trans (deg_lt hx)
    have pos : 2 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have rem := Nat.mod_lt (S.card+r-1) (show 0 < r by omega)
    have eq := Nat.mod_add_div (S.card+r-1) r
    change (S.card+r-1)%r + r*s = _ at eq
    have sz : S.card ≤ r*s := by omega
    have lo : r*(s-1) < S.card := by rw [Nat.mul_sub,mul_one]; omega
    have ks : 2*(outside G r x).card ≤ s := test.elim (fun h => by omega) And.left
    obtain ⟨A,as',ind,ca,lb,ub,ho,none⟩ := select_first hr ds other hx high
      (by omega : r-1+1 = r) free sz ks pos lo
    exact add_independent as' ind ⟨ca.1, by omega⟩ (clean kk (by omega) ho none) lb
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)]) (by omega)

lemma other_le (x : V) (mx : ∀ y, G.degree y ≤ G.degree x)
    (snd : (Finset.univ.filter fun y => r < G.degree y).card ≤ 1) :
    ∀ y, y ≠ x → G.degree y ≤ r := by
  intro y ne
  by_contra! h
  exact ne (Finset.card_le_one.mp snd y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans_le (mx y)⟩))

theorem clsw (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.clsw_conjecture_sufficient.{u} := by
  intro V _ G _ r hr _ ds snd x mx
  dsimp only
  intro test
  apply good_all.mp
  apply clsw_ind kk hr ds (other_le x mx snd) (Finset.mem_univ _)
  rcases test with h|⟨h,free⟩
  · exact Or.inl h
  right
  rw [Finset.card_univ]
  refine ⟨h,fun Q hq => ?_⟩
  exact (cliqueFree_induce_iff _ _ _).mp free
    (t := Q) (fun _ hv => (Finset.mem_erase.mp (hq hv)).1)

theorem clsw_three (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.clsw_conjecture_r3.{u} := by
  intro V _ G _ hn ds
  have data : DS G 3 := ds
  have non : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_univ]; omega)
  obtain ⟨x,_,mx⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) non
  have snd : (Finset.univ.filter fun v => 3 < G.degree v).card ≤ 1 := by
    have eq : (Finset.univ.filter fun v => 3 < G.degree v) =
        (Finset.univ.filter fun v => 2*3-2 ≤ G.degree v) := by
      ext; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; omega
    rw [eq]
    exact Nat.le_of_lt_succ (data.1 2 (by omega) (by omega))
  have lim := other_le x (fun y => mx y (Finset.mem_univ _)) snd
  by_cases ore : HasOreDegreeLe G 6
  · exact good_all.mp (ds_ore kk (by omega) data (fun u _ v _ e => by
      rw [deg_all,deg_all]; exact ore _ _ e))
  have pair : ∃ y, G.Adj x y ∧ 3 ≤ G.degree y ∧ 3 < G.degree x := by
    unfold HasOreDegreeLe at ore
    push Not at ore
    obtain ⟨v,y,e,h⟩ := ore
    have bd := ds_bound data (by omega) x
    by_cases a : v = x
    · subst v
      have := lim y (Ne.symm e.ne)
      exact ⟨y,e,by omega,by omega⟩
    have := lim _ a
    by_cases z : y = x
    · subst y; exact ⟨v,e.symm,by omega,by omega⟩
    have := lim _ z
    omega
  obtain ⟨y,xy,yh,xh⟩ := pair
  let K := outside G 3 x
  have xk : x ∉ K := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have yk : y ∉ insert x K := by
    intro h
    rcases Finset.mem_insert.mp h with e|h'
    · exact xy.ne e.symm
    exact (Finset.mem_filter.mp h').2.2.1 xy
  have le := (high_count (G := G) (T := insert y (insert x K)) (k := 3) (by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact yh
    rcases Finset.mem_insert.mp h with rfl|h'
    · exact xh.le
    exact (Finset.mem_filter.mp h').2.2.2.ge)).trans data.2
  rw [Finset.card_insert_of_notMem yk,Finset.card_insert_of_notMem xk] at le
  exact good_all.mp (clsw_ind kk (by omega) data lim (Finset.mem_univ _) (Or.inl
    (show K.card ≤ 1 by omega)))

end
end KKOre.Full
