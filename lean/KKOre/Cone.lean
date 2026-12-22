module

public import KKOre.Prescribe

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section

set_option maxHeartbeats 2200000
universe u
variable {V : Type u} {G : SimpleGraph V} {b r q : ℕ} {x : V}
  {R S T U D Q : Finset V}

lemma extra_color (dis : Disjoint S T) {c : V → Fin b} (hc : Part G S c)
    (ht : Independent G T) :
    ∃ f : V → Fin (b+1), Part G (S ∪ T) f ∧ mass (S ∪ T) f 0 = T.card ∧
      ∀ i : Fin b, mass (S ∪ T) f i.succ = mass S c i := by
  obtain ⟨f,hf,mf,_⟩ := glue dis (G := G) (c := fun v => (c v).succ) (d := fun _ => 0)
    (fun _ hu _ hv e h => hc _ hu _ hv e (Fin.succ_injective _ h))
    (fun _ hu _ hv e => (ht _ hu _ hv e).elim) (fun _ _ _ _ _ => Fin.succ_ne_zero _)
  exact ⟨f,hf,by rw [mf]; simp [mass],fun i => by
    rw [mf]
    have h0 : mass T (fun _ => (0 : Fin (b+1))) i.succ = 0 := by
      simp [mass, (Fin.succ_ne_zero i).symm]
    rw [h0, add_zero]
    simp [mass]⟩

lemma perm_mass (e : Equiv.Perm (Fin r)) (S : Finset V) (c : V → Fin r) (i : Fin r) :
    mass S (fun v => e.symm (c v)) i = mass S c (e i) := by
  simp [mass,Equiv.symm_apply_eq]

lemma two_slots (hb : 2 ≤ b) (p : Fin b → ℕ) (h : Balanced p)
    (lo : b*q+2 ≤ ∑ i, p i) (hi : (∑ i, p i) ≤ b*(q+1)+1) :
    ∃ a d : Fin b, a ≠ d ∧
      (∀ i, i = a ∨ i = d → q+1 ≤ p i ∧ p i ≤ q+2) ∧
      ∀ i, i ≠ a → i ≠ d → q ≤ p i ∧ p i ≤ q+1 := by
  obtain ⟨i,_,_⟩ := distinct hb
  obtain ⟨a,_,ma⟩ := Finset.exists_max_image Finset.univ p ⟨i,Finset.mem_univ _⟩
  let A := Finset.univ.erase a
  have ca : A.card+1 = b := by
    unfold A
    rw [Finset.card_erase_add_one (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  obtain ⟨d,hd,md⟩ := Finset.exists_max_image A p (Finset.card_pos.mp (by omega))
  have da := (Finset.mem_erase.mp hd).1
  have dm := ma d (Finset.mem_univ _)
  have large : q+1 ≤ p d := by
    by_contra! hn
    have le : ∑ v ∈ A, p v ≤ ∑ _v ∈ A, q :=
      Finset.sum_le_sum (fun v hv => (md v hv).trans (by omega))
    rw [Finset.sum_const,smul_eq_mul] at le
    have := h a d
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at lo
    change b*q+2 ≤ p a + ∑ v ∈ A, p v at lo
    nlinarith [congrArg (fun n => n*q) ca]
  have small : p a ≤ q+2 := by
    by_contra! hn
    have le : ∑ _i : Fin b, (q+2) ≤ ∑ i, p i :=
      Finset.sum_le_sum (fun v _ => by have := h a v; omega)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at le
    nlinarith
  have dmax : p d ≤ q+1 := by
    by_contra! hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hi
    change p a + (∑ v ∈ A, p v) ≤ _ at hi
    -- The second large class contributes a further unit in A.
    have strict : ∑ _v ∈ A, (q+1) < ∑ v ∈ A, p v :=
      Finset.sum_lt_sum (fun v _ => by have := h a v; omega) ⟨d,hd,hn⟩
    rw [Finset.sum_const,smul_eq_mul] at strict
    have lower : q+2 ≤ p a := by omega
    nlinarith [congrArg (fun n => n*(q+1)) ca]
  refine ⟨a,d,Ne.symm da,?_,?_⟩
  · rintro v (rfl|rfl) <;> omega
  intro v va _
  have := md v (Finset.mem_erase.mpr ⟨va,Finset.mem_univ _⟩)
  have := h d v
  omega

lemma cone_finish (hb : 2 ≤ b) (bi : Bi G b D) (nx : x ∉ D)
    (dis : Disjoint (insert x D) R)
    (sep : ∀ v ∈ insert x D, ∀ w ∈ R, ¬ G.Adj v w)
    (sub : S ⊆ R) (ind : Independent G S) (sz : S.card+1 = q ∨ S.card = q)
    (good : Good G (R \ S) b)
    (lo : b*q+2 ≤ (R \ S).card) (hi : (R \ S).card ≤ b*(q+1)+1) :
    Good G (insert x D ∪ R) (b+1) := by
  obtain ⟨c,hc,he⟩ := good
  obtain ⟨a,d,ad,large,mid⟩ := two_slots (q := q) hb _ he (by rwa [mass_sum]) (by rwa [mass_sum])
  obtain ⟨g,hg,gs,gt,go⟩ := bi_profile hb bi (Ne.symm ad)
  obtain ⟨h,hh,hx,hm⟩ := extra_color (T := {x}) (by simp [nx] : Disjoint D {x}) hg
    (by simp [Independent])
  have eq : D ∪ {x} = insert x D := by ext; simp
  rw [eq] at hh hx hm
  rw [Finset.card_singleton] at hx
  obtain ⟨k,hk,ks,km⟩ := extra_color (away R S).symm hc ind
  rw [Finset.union_comm (R \ S),sdiff_join sub] at hk ks km
  let e := Equiv.swap (0 : Fin (b+1)) a.succ
  obtain ⟨f,hf,mf,_⟩ := glue dis (c := fun v => e.symm (h v))
    (fun v hv w hw a' => e.symm.injective.ne (hh v hv w hw a')) hk
    (fun v hv w hw a' => (sep v hv w hw a').elim)
  have range : ∀ i, q+2 ≤ mass (insert x D ∪ R) f i ∧
      mass (insert x D ∪ R) f i ≤ q+3 := by
    intro i
    rw [mf,perm_mass]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [show e 0 = a.succ from Equiv.swap_apply_left _ _,hm,gt,ks]
      omega
    rw [km]
    by_cases ja : j = a
    · subst j
      rw [show e a.succ = 0 from Equiv.swap_apply_right _ _,hx]
      have := large a (Or.inl rfl)
      omega
    rw [show e j.succ = j.succ from Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun h' => ja (Fin.succ_injective _ h')),hm]
    by_cases jd : j = d
    · subst j
      rw [gs]
      have := large d (Or.inr rfl)
      omega
    rw [go j jd ja]
    have := mid j ja jd
    omega
  exact ⟨f,hf,fun i j => by have := range i; have := range j; omega⟩

def Small (G : SimpleGraph V) (R : Finset V) (r : ℕ) :=
  R.card ≤ 1 ∨ (r = 3 ∧ Nonempty (G.induce (R : Set V) ≃g
    completeBipartiteGraph (Fin 1) (Fin 3)))

lemma star_iso {H : SimpleGraph V} (bi : IsExceptionalBicliqueAt 2 H) :
    Nonempty (H ≃g completeBipartiteGraph (Fin 1) (Fin 3)) := by
  obtain ⟨m,⟨k,hk⟩,lo,hi,⟨e⟩⟩ := bi
  have : m = 1 ∨ m = 3 := by omega
  rcases this with rfl|rfl
  · exact ⟨e⟩
  let f : completeBipartiteGraph (Fin 3) (Fin 1) ≃g completeBipartiteGraph (Fin 1) (Fin 3) :=
    { toEquiv := Equiv.sumComm _ _
      map_rel_iff' := by rintro (_|_) (_|_) <;> simp }
  exact ⟨e.trans f⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma nonclique_budget (hb : 2 ≤ b) (ho : Ore G R b)
    (free : ∀ Q ⊆ R, ¬ G.IsNClique (b+1) Q) (large : ¬ Small G R (b+1))
    (_lo : (b+1)*q < R.card) (hi : R.card ≤ (b+1)*(q+1)) :
    (blocks G R b).card ≤ q ∧ (R.card = (b+1)*q+1 → (blocks G R b).card < q) := by
  let F := blocks G R b
  have sz : ∀ D ∈ F, b+2 ≤ D.card := by
    intro D hD
    rcases bad_kind (by omega) ho hD with h|⟨_,h⟩|⟨_,_,_⟩
    · exact (free D (in_blocks.mp hD).1 h).elim
    · have := bi_size h
      omega
    omega
  have cm : F.card*(b+2) ≤ R.card := blocks_bound (by omega) ho F (fun _ h => h)
    (fun _ h => (in_blocks.mp h).1) sz
  have lim : F.card ≤ q := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right (b+2) (show q+1 ≤ F.card by omega)]
  refine ⟨lim,fun eq => ?_⟩
  change F.card < q
  by_contra! ge
  have pos : 1 < R.card := by
    by_contra! h
    exact large (Or.inl h)
  have qp : 0 < q := by
    by_contra! he
    rw [show q = 0 by omega,mul_zero] at eq
    omega
  have one : q = 1 := by
    have bound : q ≤ 1 := by nlinarith [Nat.mul_le_mul_right (b+2) ge]
    omega
  obtain ⟨D,hD⟩ := Finset.card_pos.mp (qp.trans_le ge)
  have big := sz D hD
  have dr := Finset.eq_of_subset_of_card_le (in_blocks.mp hD).1 (by
    rw [one,mul_one] at eq
    omega)
  subst D
  rw [one,mul_one] at eq
  rcases bad_kind (by omega) ho hD with h|⟨_,h⟩|⟨_,_,_⟩
  · exact free R (fun _ h => h) h
  · have := bi_size h
    have two : b = 2 := by omega
    subst b
    exact large (Or.inr ⟨rfl,star_iso h⟩)
  omega

lemma cone_build (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hb : 2 ≤ b)
    (bi : Bi G b D) (nx : x ∉ D)
    (dis : Disjoint (insert x D) R)
    (sep : ∀ v ∈ insert x D, ∀ w ∈ R, ¬ G.Adj v w)
    (ho : Ore G R b) (free : ∀ Q ⊆ R, ¬ G.IsNClique (b+1) Q)
    (large : ¬ Small G R (b+1)) : Good G (insert x D ∪ R) (b+1) := by
  have cr : 1 < R.card := by
    by_contra! h
    exact large (Or.inl h)
  let q := (R.card-1)/(b+1)
  have m := Nat.mod_lt (R.card-1) (show 0 < b+1 by omega)
  have eq := Nat.mod_add_div (R.card-1) (b+1)
  change _ + (b+1)*q = _ at eq
  have lo : (b+1)*q < R.card := by omega
  have hi : R.card ≤ (b+1)*(q+1) := by rw [mul_add,mul_one]; omega
  obtain ⟨lim,bd⟩ := nonclique_budget hb ho free large lo hi
  obtain ⟨I,hI⟩ := max_ind G R
  obtain ⟨f,hf⟩ := ore_greedy ho
  have big : q ≤ I.card := by
    have := max_ind_size hI hf
    by_contra! hn
    exact lo.not_ge (this.trans (Nat.mul_le_mul_left _ hn.le))
  have hit : ∀ A ∈ blocks G R b, ∃ v ∈ I, v ∈ A := by
    intro A ha
    obtain ⟨u,hu⟩ := bad_nonempty (in_blocks.mp ha).2
    obtain ⟨v,hv,e⟩ := dominates hI ((in_blocks.mp ha).1 hu)
    exact ⟨v,hv,e.elim (fun eq => eq ▸ hu) (block_closed (by omega) ho ha _ hu _ (hI.1 hv))⟩
  let k := if R.card = (b+1)*q+1 then q-1 else q
  have cap : (blocks G R b).card ≤ k := by
    unfold k
    split
    · rename_i e
      have := bd e
      omega
    exact lim
  obtain ⟨S,si,cs,meet⟩ := trim cap (by unfold k; split <;> omega : k ≤ I.card) hit
  have sr := si.trans hI.1
  have arith : (S.card+1 = q ∨ S.card = q) ∧ b*q+2 ≤ (R \ S).card ∧
      (R \ S).card ≤ b*(q+1)+1 ∧ (S.card+1 = q → (R \ S).card ≤ b*(q+1)) := by
    rw [Finset.card_sdiff_of_subset sr]
    unfold k at cs
    split at cs
    next h =>
        have pq := bd h
        rw [add_mul,one_mul] at h
        rw [mul_add,mul_one]
        omega
    next h =>
      rw [add_mul,one_mul] at lo h hi
      omega
  exact cone_finish hb bi nx dis sep sr (fun _ hv _ hw => hI.2.1 _ (si hv) _ (si hw))
    arith.1 (clean_after kk (by omega) ho meet) arith.2.1 arith.2.2.1

omit [Fintype V] [DecidableRel G.Adj] in
lemma universal_mass {c : V → Fin r} (hc : Part G S c) (hx : x ∈ S)
    (uni : ∀ v ∈ S, x ≠ v → G.Adj x v) :
    mass S c (c x) = 1 := by
  refine Finset.card_eq_one.mpr ⟨x,Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr ⟨hx,rfl⟩,?_⟩⟩
  intro v hv
  obtain ⟨vs,e⟩ := Finset.mem_filter.mp hv
  by_contra ne
  exact hc _ hx _ vs (uni _ vs (Ne.symm ne)) e.symm

omit [Fintype V] [DecidableRel G.Adj] in
lemma star_center (h : Bi G 2 D) : ∃ y ∈ D, ∀ v ∈ D, y ≠ v → G.Adj y v := by
  obtain ⟨e⟩ := star_iso h
  let y := e.symm (.inl 0)
  refine ⟨y.val,y.property,fun v hv ne => ?_⟩
  let a : (D : Set V) := ⟨v,hv⟩
  have hu : (completeBipartiteGraph (Fin 1) (Fin 3)).IsUniversal (.inl 0) := by
    intro w hw
    cases w with
    | inl i => exact (hw (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    | inr i => simp
  have he : (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 3) ≠ e a := by
    intro eq
    have h' : y = a := by unfold y; rw [eq,RelIso.symm_apply_apply]
    exact ne (congrArg Subtype.val h')
  have adj := e.symm.map_adj_iff.mpr (hu he)
  rw [RelIso.symm_apply_apply] at adj
  exact adj

omit [Fintype V] [DecidableRel G.Adj] in
lemma cone_small (hb : 2 ≤ b) (bi : Bi G b D) (nx : x ∉ D)
    (uni : ∀ y ∈ D, G.Adj x y) (dis : Disjoint (insert x D) R)
    (small : Small G R (b+1)) : ¬ Good G (insert x D ∪ R) (b+1) := by
  rintro ⟨c,hc,he⟩
  let A := insert x D
  have ca : A.card = 2*b+1 := by rw [Finset.card_insert_of_notMem nx,bi_size bi]
  have cp : Part G A c := part_sub hc Finset.subset_union_left
  have mx : mass A c (c x) = 1 := universal_mass cp (Finset.mem_insert_self _ _) (by
    intro v hv h
    exact uni _ ((Finset.mem_insert.mp hv).resolve_left (Ne.symm h)))
  have count : (A ∪ R).card = 2*b+1+R.card := by rw [Finset.card_union_of_disjoint dis,ca]
  rcases small with cr|⟨three,star⟩
  · have up : ∀ i, mass D c i ≤ 2 := by
      intro i
      have h := (mass_bound he (s := 1) (by change _ ≤ (A ∪ R).card; omega)
        (by change (A ∪ R).card ≤ _; omega) i).2
      rw [mass_add dis,mass_insert nx] at h
      omega
    have zero : mass D c (c x) = 0 := by
      unfold A at mx
      rw [mass_insert nx] at mx
      simp at mx
      exact mx
    have hd : Part G D c := part_sub cp (Finset.subset_insert _ _)
    apply odd_no_pairs bi (c := fun v : (D : Set V) => c v.val)
      (fun u v => hd _ u.property _ v.property)
    intro i
    rw [mass_restrict]
    by_cases h : i = c x
    · exact Or.inl (h.symm ▸ zero)
    right
    by_contra ne
    let L := Finset.univ.erase (c x)
    have lt : ∑ j ∈ L, mass D c j < ∑ _j ∈ L, 2 :=
      Finset.sum_lt_sum (fun j _ => up j)
        ⟨i,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩,lt_of_le_of_ne (up i) ne⟩
    have sz := mass_sum D c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c x)),zero,zero_add,bi_size bi] at sz
    have cl : L.card = b := by
      unfold L
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
      omega
    rw [Finset.sum_const,smul_eq_mul,cl,sz] at lt
    omega
  have two : b = 2 := by omega
  subst b
  have br : Bi G 2 R := ⟨1,⟨0,rfl⟩,le_rfl,by omega,star⟩
  obtain ⟨y,hy,hy'⟩ := star_center bi
  have my : mass A c (c y) = 1 := universal_mass cp (Finset.mem_insert_of_mem hy) (by
    intro v hv h
    rcases Finset.mem_insert.mp hv with rfl|h'
    · exact (uni _ hy).symm
    exact hy' _ h' h)
  have nxy := cp x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) (uni _ hy)
  have eq : ∀ i, mass A c i + mass R c i = 3 := by
    intro i
    rw [← mass_add dis]
    exact mass_exact he (by change (A ∪ R).card = _; rw [count,bi_size br]) i
  have ex : mass R c (c x) = 2 := by have := eq (c x); omega
  have ey : mass R c (c y) = 2 := by have := eq (c y); omega
  have hp := part_sub hc (T := R) Finset.subset_union_right
  apply odd_no_pairs br (c := fun v : (R : Set V) => c v.val)
    (fun u v => hp _ u.property _ v.property)
  intro i
  rw [mass_restrict]
  by_cases ix : i = c x
  · rw [ix,ex]; exact Or.inr rfl
  by_cases iy : i = c y
  · rw [iy,ey]; exact Or.inr rfl
  left
  have hsum := mass_sum R c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c x)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm nxy,Finset.mem_univ _⟩),
    ex,ey,bi_size br] at hsum
  have le := Finset.single_le_sum (f := mass R c) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨iy,Finset.mem_erase.mpr ⟨ix,Finset.mem_univ _⟩⟩)
  omega

def Closed (G : SimpleGraph V) (S : Finset V) :=
  ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S

def FullClique (G : SimpleGraph V) (r : ℕ) (C : G.ConnectedComponent) :=
  Nonempty (G.induce C.supp ≃g completeGraph (Fin r))

def Listed (G : SimpleGraph V) (r : ℕ) (S : Finset V) :=
  (∀ C : G.ConnectedComponent, C.supp ⊆ (S : Set V) →
    FullClique G r C ∨ Nat.card C.supp = 1 ∨
      (r = 3 ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin 1) (Fin 3)))) ∧
  (∀ C E : G.ConnectedComponent, C.supp ⊆ (S : Set V) → E.supp ⊆ (S : Set V) →
    ¬ FullClique G r C → ¬ FullClique G r E → C = E)

section
omit [DecidableRel G.Adj]

omit [Fintype V] in
lemma all_in_closed (cl : Closed G R) {C : G.ConnectedComponent} {y : V} (hy : y ∈ C.supp)
    (h : y ∈ R) : C.supp ⊆ (R : Set V) :=
  fun _ hw => reach_closed (P := (· ∈ R)) (fun a z ha => cl a ha z) h
    (C.reachable_of_mem_supp hy hw)

omit [Fintype V] in
lemma listed_restrict (list : Listed G r R) (sub : T ⊆ R) : Listed G r T :=
  ⟨fun C h => list.1 C (fun _ hv => sub (h hv)),fun C E h h' =>
    list.2 C E (fun _ hv => sub (h hv)) (fun _ hv => sub (h' hv))⟩

omit [Fintype V] in
lemma listed_delete (cl : Closed G Q) (hq : G.IsNClique (b+1) Q) :
    Listed G (b+1) R ↔ Listed G (b+1) (R \ Q) := by
  refine ⟨fun h => listed_restrict h Finset.sdiff_subset,fun h => ?_⟩
  obtain ⟨C,eq⟩ := component_of_closed (clique_bad hq).1 cl
  have part : ∀ E : G.ConnectedComponent, E.supp ⊆ (R : Set V) →
      ¬ FullClique G (b+1) E → E.supp ⊆ ((R \ Q : Finset V) : Set V) := by
    intro E er no v hv
    refine Finset.mem_sdiff.mpr ⟨er hv,fun h' => no ?_⟩
    have cv : v ∈ C.supp := by rw [eq]; exact h'
    have he := ConnectedComponent.eq_of_common_vertex hv cv
    unfold FullClique
    rw [he,eq]
    exact clique_iff.mpr hq
  refine ⟨fun E he => ?_,fun E F he hf ne nf => h.2 _ _ (part _ he ne) (part _ hf nf) ne nf⟩
  by_cases a : FullClique G (b+1) E
  · exact Or.inl a
  exact h.1 E (part _ he a)

lemma small_iff_list (cl : Closed G R) (free : ∀ Q ⊆ R, ¬ G.IsNClique r Q) :
    Small G R r ↔ Listed G r R := by
  by_cases hn : R.Nonempty
  case neg =>
    have no : ∀ C : G.ConnectedComponent, ¬ C.supp ⊆ (R : Set V) := by
      intro C h
      obtain ⟨x,hx⟩ := C.nonempty_supp
      exact hn ⟨x,h hx⟩
    exact iff_of_true (Or.inl (by rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp))
      ⟨fun C h => (no C h).elim,fun C _ h => (no C h).elim⟩
  obtain ⟨v,hv⟩ := hn
  let C := G.connectedComponentMk v
  have cv : v ∈ C.supp := (ConnectedComponent.mem_supp_iff C _).mpr rfl
  have cr := all_in_closed cl cv hv
  have notk : ∀ E : G.ConnectedComponent, E.supp ⊆ (R : Set V) → ¬ FullClique G r E := by
    rintro E er ⟨e⟩
    exact free E.supp.toFinset (fun _ h => er (Set.mem_toFinset.mp h))
      (part_of_iso e (Set.coe_toFinset _))
  constructor
  · intro small
    have conn : (G.induce (R : Set V)).Connected := by
      rcases small with h|⟨_,⟨e⟩⟩
      · refine { nonempty := ⟨⟨v,hv⟩⟩, preconnected := ?_ }
        intro a d
        have e : a = d := Subtype.ext (Finset.card_le_one.mp h _ a.property _ d.property)
        rw [e]
      exact conn_iso e.symm (completeBipartiteGraph_connected (by omega) (by omega))
    obtain ⟨E,eq⟩ := component_of_closed conn cl
    have same : ∀ F : G.ConnectedComponent, F.supp ⊆ (R : Set V) → F = E := by
      intro F fr
      obtain ⟨y,hy⟩ := F.nonempty_supp
      exact ConnectedComponent.eq_of_common_vertex hy (by rw [eq]; exact fr hy)
    refine ⟨fun F fr => ?_,fun A B a h => by rw [same A a,same B h]; exact fun _ _ => rfl⟩
    right
    rw [same F fr,eq,Nat.card_eq_fintype_card,
      show Fintype.card (R : Set V) = R.card by convert Fintype.card_coe R]
    have : 0 < R.card := Finset.card_pos.mpr ⟨v,hv⟩
    exact Or.imp_left (fun h => by omega) small
  intro list
  have eq : C.supp = (R : Set V) := by
    apply Set.Subset.antisymm cr
    intro y hy
    let E := G.connectedComponentMk y
    have ey : y ∈ E.supp := (ConnectedComponent.mem_supp_iff E _).mpr rfl
    have er := all_in_closed cl ey hy
    rw [← list.2 E C er cr (notk E er) (notk C cr)]
    exact ey
  have h := (list.1 C cr).resolve_left (notk C cr)
  rw [eq,Nat.card_eq_fintype_card,
    show Fintype.card (R : Set V) = R.card by convert Fintype.card_coe R] at h
  exact Or.imp_left Eq.le h

omit [Fintype V] in
lemma drop_clique (sub : Q ⊆ S) (cl : Closed G Q) (hq : G.IsNClique (b+1) Q) :
    Good G S (b+1) ↔ Good G (S \ Q) (b+1) := by
  constructor
  · rintro ⟨c,hc,m⟩
    have inj : Set.InjOn c (Q : Set V) := by
      intro x hx y hy e
      by_contra hn
      exact hc _ (sub hx) _ (sub hy) (hq.isClique hx hy hn) e
    have sz : ∀ i, mass S c i = 1 + mass (S \ Q) c i := by
      intro i
      have h := mass_add (away S Q) c i
      rwa [sdiff_join sub,rainbow_mass inj hq.card_eq] at h
    exact ⟨c,part_sub hc Finset.sdiff_subset,fun i j => by
      have h := m i j; rw [sz,sz] at h; omega⟩
  rintro ⟨c,hc,m⟩
  obtain ⟨y,hy⟩ := bad_nonempty (clique_bad hq)
  obtain ⟨f,hf,mf⟩ := rainbow_extend (by omega) hq.card_eq sub hc
    (fun _ hu _ hv _ _ e => ((Finset.mem_sdiff.mp hv).2 (cl _ hu _ e)).elim)
    (fun _ => ⟨y,hy,fun _ hv e => ((Finset.mem_sdiff.mp hv).2 (cl _ hy _ e)).elim⟩)
  exact ⟨f,hf,fun i j => by rw [mf,mf]; have := m i j; omega⟩

end

lemma cone_ind (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hb : 2 ≤ b)
    (bi : Bi G b D) (nx : x ∉ D) (uni : ∀ y ∈ D, G.Adj x y)
    (dis : Disjoint (insert x D) R) (cl : Closed G R) (ho : Ore G R b) :
    ¬ Good G (insert x D ∪ R) (b+1) ↔ Listed G (b+1) R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases free : ∀ Q ⊆ R, ¬ G.IsNClique (b+1) Q
    · rw [← small_iff_list cl free]
      exact ⟨fun h => by
        by_contra large
        exact h (cone_build kk hb bi nx dis (fun _ a _ d e =>
          Finset.disjoint_left.mp dis a (cl _ d _ e.symm)) ho free large),cone_small hb bi nx uni dis⟩
    push Not at free
    obtain ⟨Q,sub,hq⟩ := free
    have mem := in_blocks.mpr ⟨sub,clique_bad hq⟩
    have cq : Closed G Q := fun v hv y e =>
      block_closed (by omega) ho mem v hv y (cl v (sub hv) y e) e
    have lt : R \ Q ⊂ R := by
      obtain ⟨v,hv⟩ := bad_nonempty (clique_bad hq)
      exact ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp (h (sub hv))).2 hv⟩
    have closed : Closed G (R \ Q) := by
      intro v hv y e
      obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨cl _ h _ e,fun h' => n (cq _ h' _ e.symm)⟩
    have eq : (insert x D ∪ R) \ Q = insert x D ∪ (R \ Q) := by
      ext v
      simp only [Finset.mem_sdiff,Finset.mem_union]
      have h : v ∈ insert x D → v ∉ Q := fun h h' => Finset.disjoint_left.mp dis h (sub h')
      tauto
    rw [drop_clique (sub.trans (Finset.subset_union_right (s₁ := insert x D))) cq hq,eq,
      listed_delete cq hq]
    exact ih _ lt (Disjoint.mono_right Finset.sdiff_subset dis) closed
      (ore_sub ho Finset.sdiff_subset)

lemma cone_forced (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hb : 2 ≤ b)
    (hx : G.degree x ≤ 2*b) (ho : Ore G (Finset.univ.erase x) b)
    (cf : G.CliqueFree (b+1+1)) (fail : ¬ EquitablyColorableFin G (b+1)) :
    ∃ C : G.ConnectedComponent, x ∈ C.supp ∧ (∀ y ∈ C.supp, y ≠ x → G.Adj x y) ∧
      IsExceptionalBicliqueAt b (G.induce (C.supp ∩ {x}ᶜ)) := by
  let S := Finset.univ.erase x
  have hn : b+1 < Fintype.card V := by
    by_contra! h
    exact fail (equitablyColorableFin_of_card_le G h)
  have bad : ∃ D ∈ blocks G S b, ∀ y ∈ D, G.Adj x y := by
    by_contra h
    let z : Fin 1 ↪ V := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
    have hs : S = Finset.univ \ Finset.univ.image z := by
      ext v
      simp [S,z]
      rfl
    apply fail
    refine (allocation kk (by decide : 0 < 1) (by omega : 0 < b) (by omega) hn hs ho
      (fun _ => (deg_le G S x).trans (hx.trans (Nat.le_add_right _ _))) ?_).imp
      (fun _ hc => hc.1)
    intro D hd
    have no : ¬ ∀ y ∈ D, G.Adj x y := fun h' => h ⟨D,hd,h'⟩
    push Not at no
    exact ⟨0,no⟩
  obtain ⟨D,hd,uni⟩ := bad
  have sub : D ⊆ G.neighborFinset x := fun y hy => (G.mem_neighborFinset x y).mpr (uni y hy)
  have bound := Finset.card_le_card sub
  rw [card_neighborFinset_eq_degree] at bound
  have bi : Bi G b D := by
    rcases bad_kind (by omega) ho hd with h|⟨_,h⟩|⟨_,_,_⟩
    · exact (cf _ (h.insert uni)).elim
    · exact h
    omega
  have all := Finset.eq_of_subset_of_card_le sub
    (by rw [card_neighborFinset_eq_degree,bi_size bi]; exact hx)
  have conn : (G.induce (↑(insert x D) : Set V)).Connected := by
    refine Connected.of_isUniversal (v := ⟨x,Finset.mem_insert_self _ _⟩) ?_
    rintro ⟨v,hv⟩ ne
    exact uni _ ((Finset.mem_insert.mp hv).resolve_left (fun e => ne (Subtype.ext e.symm)))
  have cl : Closed G (insert x D) := by
    intro v hv y e
    rcases Finset.mem_insert.mp hv with h|h
    · subst v
      exact Finset.mem_insert_of_mem (all.symm ▸ (G.mem_neighborFinset x y).mpr e)
    by_cases hy : y = x
    · exact Finset.mem_insert.mpr (Or.inl hy)
    exact Finset.mem_insert_of_mem (block_closed (by omega) ho hd _ h _
      (Finset.mem_erase.mpr ⟨hy,Finset.mem_univ _⟩) e)
  obtain ⟨C,eq⟩ := component_of_closed conn cl
  have nx : x ∉ D := fun h => (uni _ h).ne rfl
  refine ⟨C,by rw [eq]; exact Finset.mem_insert_self _ _,fun y hy ne => ?_,?_⟩
  · rw [eq] at hy
    exact uni _ ((Finset.mem_insert.mp hy).resolve_left ne)
  have a : C.supp ∩ {x}ᶜ = (D : Set V) := by
    rw [eq]
    ext y
    by_cases h : y = x
    · subst y; simp [nx]
    simp [h]
  rw [a]
  exact bi

lemma cone_component (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hb : 2 ≤ b)
    (ho : Ore G (Finset.univ.erase x) b) (C : G.ConnectedComponent)
    (hx : x ∈ C.supp) (uni : ∀ y ∈ C.supp, y ≠ x → G.Adj x y)
    (bi : IsExceptionalBicliqueAt b (G.induce (C.supp ∩ {x}ᶜ))) :
    ¬ EquitablyColorableFin G (b+1) ↔
    (∀ E : G.ConnectedComponent, E ≠ C → FullClique G (b+1) E ∨ Nat.card E.supp = 1 ∨
      (b+1 = 3 ∧ Nonempty (G.induce E.supp ≃g completeBipartiteGraph (Fin 1) (Fin 3)))) ∧
    (∀ E F : G.ConnectedComponent, E ≠ C → F ≠ C →
      ¬ FullClique G (b+1) E → ¬ FullClique G (b+1) F → E = F) := by
  let D := C.supp.toFinset.erase x
  let R := Finset.univ \ insert x D
  have eq : insert x D = C.supp.toFinset := Finset.insert_erase (Set.mem_toFinset.mpr hx)
  have d : (D : Set V) = C.supp ∩ {x}ᶜ := by ext; simp [D,and_comm]
  have mem : ∀ v, v ∈ R ↔ v ∉ C.supp := by intro v; simp [R,eq]
  have closed : Closed G R := fun v hv y e =>
    (mem _).mpr (fun h => (mem _).mp hv ((C.mem_supp_congr_adj e).mpr h))
  have sub : R ⊆ Finset.univ.erase x := fun v hv =>
    Finset.mem_erase.mpr ⟨fun e => (mem v).mp hv (e.symm ▸ hx),Finset.mem_univ _⟩
  have bd : Bi G b D := by unfold Bi; rwa [d]
  have i := cone_ind kk hb bd (Finset.notMem_erase x _)
    (fun y hy => uni y (Set.mem_toFinset.mp (Finset.mem_erase.mp hy).2) (Finset.mem_erase.mp hy).1)
    (away Finset.univ (insert x D)) closed (ore_sub ho sub)
  change (¬ Good G (insert x D ∪ (Finset.univ \ insert x D)) (b+1) ↔ Listed G (b+1) R) at i
  rw [sdiff_join (Finset.subset_univ _),good_all] at i
  change (¬ EquitablyColorableFin G (b+1) ↔ Listed G (b+1) R) at i
  have compat (E : G.ConnectedComponent) : E.supp ⊆ (R : Set V) ↔ E ≠ C := by
    constructor
    · rintro h rfl
      exact (mem x).mp (h hx) hx
    exact fun h v hv => (mem v).mpr (fun a => h (ConnectedComponent.eq_of_common_vertex hv a))
  unfold Listed at i
  simp only [compat] at i
  exact i

theorem one_vertex (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.one_vertex_exact_obstruction.{u} := by
  intro V _ G _ r hr x hx ho
  cases r with
  | zero => omega
  | succ b =>
    have hb : 2 ≤ b := by omega
    rw [show 2*(b+1)-2 = 2*b by omega] at hx ho
    have o : Ore G (Finset.univ.erase x) b :=
      ore_of_set (by ext; simp : (↑(Finset.univ.erase x) : Set V) = {x}ᶜ) ho
    constructor
    · intro fail
      by_cases h : G.CliqueFree (b+1+1)
      · obtain ⟨C,m,u,a⟩ := cone_forced kk hb hx o h fail
        exact Or.inr ⟨C,m,u,a,(cone_component kk hb o C m u a).mp fail⟩
      exact Or.inl h
    rintro (h|⟨C,m,u,a,l⟩)
    · rintro ⟨c,hc,_⟩
      exact h ((show G.Colorable (b+1) from
        ⟨Coloring.mk c (fun {v w} e => hc v w e)⟩).cliqueFree (by omega))
    exact (cone_component kk hb o C m u a).mpr l

end
end KKOre.Full
