module

public import KKOre.Cubic

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section
set_option maxHeartbeats 2000000
universe u
variable {V : Type u} {G : SimpleGraph V} {S I T : Finset V} {r b s : ℕ}
  {c : V → Fin r} {x y z v : V}

lemma almost_total {p : Fin r → ℕ} {a d : Fin r} (ne : a ≠ d) (low : p a+1 = s)
    (high : p d = s+1) (mid : ∀ i, i ≠ a → i ≠ d → p i = s) :
    ∑ i, p i = r*s := by
  have eq : ∀ i, p i + (if i = a then 1 else 0) = s + (if i = d then 1 else 0) := by
    intro i
    by_cases ia : i = a
    · subst i; simp [ne,low]
    by_cases id' : i = d
    · subst i; simp [Ne.symm ne,high]
    simp [ia,id',mid i ia id']
  have := Finset.sum_congr (Finset.ext (fun _ => Iff.rfl) : (Finset.univ : Finset (Fin r)) =
    Finset.univ) (fun i _ => eq i)
  simpa [Finset.sum_add_distrib] using this

lemma add_class (no : ¬ Near G S (b+1)) (sub : I ⊆ S) (hi : Independent G I)
    (eq : S.card = (b+1)*I.card) (hb : 0 < b)
    (alt : Good G (S \ I) b ∨ Near G (S \ I) b) :
    ∃ f : V → Fin (b+1), Equal G S f ∧ ∀ z ∈ S, f z = 0 ↔ z ∈ I := by
  have sz : (S \ I).card = b*I.card := by
    rw [Finset.card_sdiff_of_subset sub,eq,add_mul,one_mul,Nat.add_sub_cancel]
  rcases alt with ⟨g,hg,e⟩|⟨g,hg,n,a,d,ne,lo,high,mid⟩
  · obtain ⟨f,hf,mf,fs,fi⟩ := glue (away S I) (c := fun _ => (0 : Fin (b+1)))
      (d := fun u => (g u).succ) (fun _ hu _ hv e => (hi _ hu _ hv e).elim)
      (fun _ hu _ hv e he => hg _ hu _ hv e (Fin.succ_injective _ he))
      (fun _ _ _ _ _ => Ne.symm (Fin.succ_ne_zero _))
    rw [sdiff_join sub] at hf mf
    have all : ∀ j, mass S f j = I.card := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [mf]; simp [mass]
      rw [mf]; simpa [mass, (Fin.succ_ne_zero i).symm] using mass_exact e sz i
    refine ⟨f,⟨hf,fun i j => (all i).trans (all j).symm⟩,fun z hz => ?_⟩
    by_cases zi : z ∈ I
    · exact iff_of_true (fs z zi) zi
    rw [fi _ (Finset.mem_sdiff.mpr ⟨hz,zi⟩)]
    exact iff_of_false (Fin.succ_ne_zero _) zi
  obtain ⟨f,hf,m0,m⟩ := extra_color (away S I).symm hg hi
  rw [Finset.union_comm,sdiff_join sub] at hf m0 m
  have total := almost_total ne lo high mid
  rw [mass_sum,sz] at total
  have ni := Nat.eq_of_mul_eq_mul_left hb total
  exfalso
  refine no ⟨f,hf,n,a.succ,d.succ,fun q => ne (Fin.succ_injective _ q),
    by rw [m,lo],by rw [m,high],?_⟩
  intro j
  refine Fin.cases (fun _ _ => m0.trans ni) (fun i ia id' => ?_) j
  rw [m]
  exact mid _ (fun q => ia (congrArg Fin.succ q)) (fun q => id' (congrArg Fin.succ q))

variable [Fintype V] [DecidableRel G.Adj]

-- Replacing x by y in the class of x gives another independent dominating
-- set. Deleting it lowers the degree bound by one. An almost equitable
-- coloring of the rest would extend to one of the whole graph.
lemma trade (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (k : Core G S r)
    (h : Equal G S c) (hx : x ∈ S) (hy : y ∈ S) (so : Solo G S c y x) :
    ∃ (f : V → Fin r) (i : Fin r), Equal G S f ∧
      ∀ z ∈ S, f z = i ↔ z = y ∨ (z ≠ x ∧ c z = c x) := by
  cases r with
  | zero => exact Fin.elim0 (c x)
  | succ b =>
    have hb : 3 ≤ b := by
      have := k.hr
      by_contra! hn
      have eq : b = 2 := by omega
      subst b
      exact cubic_false k h ⟨x,hx⟩
    let A := S.filter fun z => c z = c x
    let I := insert y (A.erase x)
    have m : ∀ z ∈ S, z ∈ I ↔ z = y ∨ (z ≠ x ∧ c z = c x) := by
      intro z hz; simp [I,A,hz]
    have sub : I ⊆ S := Finset.insert_subset hy
      ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
    have cy := h.1 _ hy _ hx so.1
    have ny : y ∉ A.erase x := by simp [A,cy]
    have ax : x ∈ A := Finset.mem_filter.mpr ⟨hx,rfl⟩
    have sz : S.card = (b+1)*I.card := by
      unfold I
      rw [Finset.card_insert_of_notMem ny,Finset.card_erase_add_one ax]
      exact flat_mass h.2 (c x)
    have ind : Independent G I := by
      intro v hv w hw a
      have vs := sub hv
      have ws := sub hw
      rcases (m _ vs).mp hv with rfl|⟨vn,ve⟩ <;> rcases (m _ ws).mp hw with rfl|⟨wn,we⟩
      · exact a.ne rfl
      · exact wn (so.2 _ ws a we)
      · exact vn (so.2 _ vs a.symm ve)
      exact h.1 _ vs _ ws a (ve.trans we.symm)
    have cap : Cap G (S \ I) b := by
      intro v hv
      obtain ⟨vs,vn⟩ := Finset.mem_sdiff.mp hv
      have vy : v ≠ y := fun e => vn ((m v vs).mpr (Or.inl e))
      have ex : ∃ w ∈ I, G.Adj v w := by
        by_cases vx : v = x
        · subst v; exact ⟨y,Finset.mem_insert_self _ _,so.1.symm⟩
        have dif : c v ≠ c x := fun e => vn ((m v vs).mpr (Or.inr ⟨vx,e⟩))
        by_cases sy : Solo G S c v x
        · exact ⟨y,Finset.mem_insert_self _ _,incoming_clique h k.no k.cap hx vs hy vy sy so⟩
        by_contra! bad
        have force : ∀ w ∈ S, G.Adj v w → c w = c x → w = x := by
          intro w hw a e
          by_contra ne
          exact bad w ((m _ hw).mpr (Or.inr ⟨ne,e⟩)) a
        obtain ⟨w,hw,aw,e⟩ := seen h k.no vs _ dif
        exact sy ⟨(force _ hw aw e) ▸ aw,force⟩
      obtain ⟨w,hw,a⟩ := ex
      have := cost_one (sub hw) (fun e => (Finset.mem_sdiff.mp e).2 hw)
        (Finset.sdiff_subset : S \ I ⊆ S) a
      have := k.cap v vs
      omega
    have o : Ore G (S \ I) b := fun v hv w hw _ => by
      have := cap _ hv; have := cap _ hw; omega
    obtain ⟨f,ef,mi⟩ := add_class k.no sub ind sz (by omega)
      (local_alt kk hb o (fun Q q => k.lacks Q (q.trans Finset.sdiff_subset)))
    exact ⟨f,0,ef,fun z hz => (mi _ hz).trans (m _ hz)⟩

lemma prepare_trade (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (k : Core G S r)
    (h : Equal G S c) (hv : v ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (av : G.Adj v x) (ay : G.Adj v y) (ne : x ≠ y) (e : c x = c y) :
    ∃ (f : V → Fin r) (a : V), Equal G S f ∧ a ∈ S ∧ Solo G S f v a ∧
      (∀ t ∈ S, ¬ G.Adj v t → c t = c x → f t = f a) ∧
      (∀ t ∈ S, G.Adj v t → f t = f a → c t = c x) := by
  obtain ⟨p,hp,q,hq,ep,so,na,side⟩ := repeat_aux k h hv hx hy av ay ne e
  obtain ⟨f,i,hf,mem⟩ := trade kk k h hp hq so
  have vp : G.Adj v p := side.elim (fun s => s.symm ▸ av) (fun s => s.symm ▸ ay)
  have ex : ∃ a ∈ S, G.Adj v a ∧ a ≠ p ∧ c a = c x := by
    rcases side with rfl|rfl
    · exact ⟨y,hy,ay,Ne.symm ne,e.symm⟩
    exact ⟨x,hx,av,ne,rfl⟩
  obtain ⟨a,ha,va,ap,ea⟩ := ex
  have fa := (mem a ha).mpr (Or.inr ⟨ap,ea.trans ep.symm⟩)
  have keep : ∀ t ∈ S, G.Adj v t → f t = f a → t ≠ p ∧ c t = c x := by
    intro t ht at' et
    obtain ⟨np,cp⟩ := ((mem t ht).mp (et.trans fa)).resolve_left (fun e' => na (e' ▸ at'))
    exact ⟨np,cp.trans ep⟩
  have inj := unique_rest h k.no k.cap hv (adj_in.mpr ⟨vp,hp⟩)
    (adj_in.mpr ⟨va,ha⟩) (Ne.symm ap) (ep.trans ea.symm)
  refine ⟨f,a,hf,ha,⟨va,fun t ht at' et => ?_⟩,fun t ht nt et => ?_,
    fun t ht at' et => (keep t ht at' et).2⟩
  · have m := keep t ht at' et
    exact inj (Finset.mem_erase.mpr ⟨m.1,adj_in.mpr ⟨at',ht⟩⟩)
      (Finset.mem_erase.mpr ⟨ap,adj_in.mpr ⟨va,ha⟩⟩) (m.2.trans ea.symm)
  rw [fa]
  exact (mem _ ht).mpr (Or.inr ⟨fun e' => nt (e'.symm ▸ vp),et.trans ep.symm⟩)

-- Grow the prescribed independent set inside a single color class.
-- If two neighbors block the next vertex, prepare_trade removes one
-- of them without disturbing any prescribed vertex.
lemma monochrome (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (k : Core G S r)
    (base : Equal G S c) (sub : I ⊆ S) (ind : Independent G I) :
    ∃ (f : V → Fin r) (i : Fin r), Equal G S f ∧ ∀ v ∈ I, f v = i := by
  induction I using Finset.induction_on with
  | empty =>
    have := k.hr
    exact ⟨c,⟨0,by omega⟩,base,by simp⟩
  | @insert v I _ ih =>
    obtain ⟨hv,is⟩ := Finset.insert_subset_iff.mp sub
    obtain ⟨g,i,hg,gi⟩ := ih is (fun _ a _ b => ind _
      (Finset.mem_insert_of_mem a) _ (Finset.mem_insert_of_mem b))
    have free : ∀ t ∈ I, ¬ G.Adj v t :=
      fun _ a => ind _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem a)
    by_cases vi : g v = i
    · exact ⟨g,i,hg,by simpa [vi] using gi⟩
    obtain ⟨x,hx,ax,cx⟩ := seen hg k.no hv _ vi
    have seed : ∃ (f : V → Fin r) (a : V), Equal G S f ∧ a ∈ S ∧ Solo G S f v a ∧
        ∀ t ∈ I, f t = f a := by
      by_cases so : Solo G S g v x
      · exact ⟨g,x,hg,hx,so,fun t ht => (gi t ht).trans cx.symm⟩
      have dup : ∃ y ∈ S, G.Adj v y ∧ g y = g x ∧ y ≠ x := by
        by_contra! hn; exact so ⟨ax,hn⟩
      obtain ⟨y,hy,ay,e,n⟩ := dup
      obtain ⟨f,a,hf,ha,s,keep,_⟩ := prepare_trade kk k hg hv hx hy ax ay (Ne.symm n) e.symm
      exact ⟨f,a,hf,ha,s,fun t ht => keep t (is ht) (free _ ht) ((gi t ht).trans cx.symm)⟩
    obtain ⟨f,a,hf,ha,s,keep⟩ := seed
    obtain ⟨d,j,ed,m⟩ := trade kk k hf ha hv s
    refine ⟨d,j,ed,fun t ht => (m _ (sub ht)).mpr ?_⟩
    rcases Finset.mem_insert.mp ht with rfl|h
    · exact Or.inl rfl
    exact Or.inr ⟨fun q => free _ h (q.symm ▸ s.1),keep _ h⟩

lemma core_rigid (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (k : Core G S r)
    (base : Equal G S c) : Rigid G S r := by
  intro d hd
  let a : Fin r := ⟨0,by have := k.hr; omega⟩
  let s := mass S c a
  have n : S.card = r*s := flat_mass base.2 a
  have le : ∀ j, mass S d j ≤ s := by
    intro j
    let I := S.filter fun v => d v = j
    have ind : Independent G I := by
      intro x hx y hy e
      obtain ⟨xs,ex⟩ := Finset.mem_filter.mp hx
      obtain ⟨ys,ey⟩ := Finset.mem_filter.mp hy
      exact hd _ xs _ ys e (ex.trans ey.symm)
    obtain ⟨f,i,hf,hi⟩ := monochrome kk k base (Finset.filter_subset _ _) ind
    have eq := Nat.eq_of_mul_eq_mul_left (by have := k.hr; omega : 0 < r)
      ((flat_mass hf.2 i).symm.trans n)
    rw [← eq]
    exact Finset.card_le_card fun v hv =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,hi v hv⟩
  have all (j) : mass S d j = s := by
    by_contra ne
    have lt : ∑ i, mass S d i < ∑ _i : Fin r, s := Finset.sum_lt_sum
      (fun i _ => le i) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (le _) ne⟩
    rw [mass_sum,n] at lt
    simp at lt
  exact fun i j => (all i).trans (all j).symm

end
end KKOre.Full
