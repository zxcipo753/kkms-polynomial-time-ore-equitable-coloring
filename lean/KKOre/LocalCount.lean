module

public import KKOre.Selection
public import KKOre.SingleClass
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A surplus of two at a terminal class

The graph in a reduction is kept on the ambient vertex type. Its restriction
to the surviving payers is the payer graph. Only edges between original payers
are added, so vertex names stay the same throughout the trace.
-/

open scoped Finset
open SimpleGraph KKOre.SpecGate Classical

namespace KKOre
noncomputable section

def epsInt {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (v : V) : ℤ := (G.degree v : ℤ) - (r : ℤ)

section Excess
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {r : ℕ} {u v : V}

lemma epsInt_add_le_zero (h : HasOreDegreeLe G (2 * r)) (e : G.Adj u v) :
    epsInt G r u + epsInt G r v ≤ 0 := ore_eps_add_le_zero h e

lemma epsInt_pos_iff : 0 < epsInt G r v ↔ IsLarge G r v := by
  unfold epsInt IsLarge
  omega

lemma epsInt_eq_zero_iff : epsInt G r v = 0 ↔ IsRegular G r v := by
  unfold epsInt IsRegular
  omega

lemma epsInt_neg_iff : epsInt G r v < 0 ↔ IsLow G r v := by
  unfold epsInt IsLow
  omega

end Excess

structure PortShortening (V : Type*) where
  t₁ : V
  p₁ : V
  t₂ : V
  p₂ : V

structure CliqueStep (V : Type*) where
  center : V
  clique : Finset V
  portEdge : Option (PortShortening V)

section Hall
variable {b : ℕ}

private lemma sdr_aux (F : Fin (b + 1) → Finset (Fin (b + 1)))
    (small : ∀ S : Finset (Fin (b + 1)), S.Nonempty → S.card ≤ b →
      ∃ i ∈ S, (F i).card + S.card ≤ b + 1)
    (all : ∀ a, ∃ i, a ∉ F i) :
    ∃ f : Fin (b + 1) ≃ Fin (b + 1), ∀ i, f i ∉ F i := by
  let L := fun i => Finset.univ \ F i
  have hall : ∀ S : Finset (Fin (b + 1)), S.card ≤ (S.biUnion L).card := by
    intro S
    by_cases h : S.Nonempty
    · by_cases hS : S.card ≤ b
      · obtain ⟨i, hi, hle⟩ := small S h hS
        have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (F i))
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        exact le_trans (show S.card ≤ (L i).card by unfold L; omega)
          (Finset.card_le_card @fun _ ha => Finset.mem_biUnion.mpr ⟨i, hi, ha⟩)
      · have eq : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_univ, Fintype.card_fin]; omega)
        apply Finset.card_le_card
        intro a _
        obtain ⟨i, hi⟩ := all a
        exact Finset.mem_biUnion.mpr ⟨i, by rw [eq]; exact Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
    · have hz := mt Finset.card_pos.mp h
      omega
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (Finset.mem_sdiff.mp (hm i)).2⟩

theorem exists_sdr_of_forbid_single (hb : 1 ≤ b)
    (F : Fin (b + 1) → Finset (Fin (b + 1))) (hcard : ∀ i, (F i).card ≤ 1)
    (hnocom : ∀ a, ∃ i, a ∉ F i) :
    ∃ f : Fin (b + 1) ≃ Fin (b + 1), ∀ i, f i ∉ F i := by
  refine sdr_aux F (fun S h hs => ?_) hnocom
  obtain ⟨i, hi⟩ := h
  refine ⟨i, hi, ?_⟩
  have le : (F i).card ≤ min 1 b := le_min (hcard i) ((hcard i).trans hb)
  rw [Nat.add_comm]
  exact Nat.add_le_add hs (le.trans (min_le_left _ _))

theorem exists_sdr_of_forbid_common (hb : 3 ≤ b)
    (F : Fin (b + 1) → Finset (Fin (b + 1))) (hcard : ∀ i, (F i).card ≤ 2)
    (htwo : (Finset.univ.filter (fun i => (F i).card = 2)).card ≤ b - 1)
    (hnocom : ∀ a, ∃ i, a ∉ F i) :
    ∃ f : Fin (b + 1) ≃ Fin (b + 1), ∀ i, f i ∉ F i := by
  refine sdr_aux F (fun S h hs => ?_) hnocom
  by_contra hn
  have sub : S ⊆ Finset.univ.filter (fun i => (F i).card = 2) := by
    intro i hi
    have hgt : ¬ (F i).card + S.card ≤ b + 1 := fun z => hn ⟨i, hi, z⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hcard i; omega⟩
  have hle := (Finset.card_le_card sub).trans htwo
  obtain ⟨i, hi⟩ := h
  exact hn ⟨i, hi, by have := hcard i; omega⟩

end Hall

namespace LocalCount

variable {V : Type} {r b q : ℕ} {H : SimpleGraph V} {U W K D T : Finset V}
  {L : Finset (Fin r)} {f g : V → Fin r} {u v w x : V}

def ProperOn (H : SimpleGraph V) (U : Finset V) (f : V → Fin r) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → f u ≠ f v

def tally (U : Finset V) (f : V → Fin r) (i : Fin r) :=
  (U.filter (fun v => f v = i)).card

lemma ProperOn.mono (h : ProperOn H U f) (sub : W ⊆ U) : ProperOn H W f :=
  fun a ha z hz => h a (sub ha) z (sub hz)

lemma tally_union (hd : Disjoint U W) (f : V → Fin r) (i : Fin r) :
    tally (U ∪ W) f i = tally U f i + tally W f i := by
  unfold tally
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd)]

lemma tally_insert (h : w ∉ U) (f : V → Fin r) (i : Fin r) :
    tally (insert w U) f i = tally U f i + if f w = i then 1 else 0 := by
  have eq : insert w U = ({w} : Finset V) ∪ U := by ext; simp
  have dis : Disjoint ({w} : Finset V) U := by
    rw [Finset.disjoint_left]
    intro z hz hu
    exact h ((Finset.mem_singleton.mp hz) ▸ hu)
  have single : tally {w} f i = if f w = i then 1 else 0 := by
    by_cases e : f w = i <;> simp [tally, Finset.filter_singleton, e]
  rw [eq,tally_union dis,single,Nat.add_comm]

lemma tally_congr (h : ∀ a ∈ U, f a = g a) (i : Fin r) : tally U f i = tally U g i := by
  unfold tally
  congr 1
  ext a
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨ha, he⟩ => ⟨ha, (h a ha).symm.trans he⟩,
    fun ⟨ha, he⟩ => ⟨ha, (h a ha).trans he⟩⟩

def NoCommon (R : V → V → Prop) (K : Finset V) (L : Finset (Fin r)) (f : V → Fin r) :=
  ∀ i ∈ L, ∃ t ∈ K, ∀ p, R t p → f p ≠ i

def OnePort (R : V → V → Prop) (K : Finset V) :=
  ∀ t ∈ K, ∀ p z, R t p → R t z → p = z

def Fits (R : V → V → Prop) (K : Finset V) (f a : V → Fin r) :=
  ∀ t ∈ K, ∀ p, R t p → a t ≠ f p

structure Rainbow (K : Finset V) (L : Finset (Fin r)) (a : V → Fin r) : Prop where
  mem : ∀ t ∈ K, a t ∈ L
  inj : ∀ t ∈ K, ∀ z ∈ K, a t = a z → t = z
  onto : ∀ i ∈ L, ∃ t ∈ K, a t = i

def patch (K : Finset V) (a f : V → Fin r) (v : V) := if v ∈ K then a v else f v

lemma patch_in {a : V → Fin r} (h : v ∈ K) : patch K a f v = a v := by simp [patch, h]

lemma patch_out {a : V → Fin r} (h : v ∉ K) : patch K a f v = f v := by simp [patch, h]

lemma Rainbow.tally_patch {a : V → Fin r} (ha : Rainbow K L a) (hd : Disjoint K U)
    (f : V → Fin r) (i : Fin r) (hi : i ∈ L) :
    tally (K ∪ U) (patch K a f) i = tally U f i + 1 := by
  obtain ⟨t, ht, hti⟩ := ha.onto i hi
  have he : K.filter (fun v => patch K a f v = i) = {t} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨ht, (patch_in ht).trans hti⟩, fun y hy => ?_⟩
    obtain ⟨hy, hyi⟩ := Finset.mem_filter.mp hy
    exact ha.inj y hy t ht ((patch_in hy).symm.trans (hyi.trans hti.symm))
  rw [tally_union hd, tally_congr (U := U) (f := patch K a f) (g := f)
    (fun y hy => patch_out (fun h => Finset.disjoint_left.mp hd h hy))]
  unfold tally
  rw [he, Finset.card_singleton, add_comm]

lemma Rainbow.proper {a : V → Fin r} (ha : Rainbow K L a)
    (h : ProperOn H U f) (fit : Fits (fun t p => H.Adj t p ∧ p ∈ U) K f a) :
    ProperOn H (K ∪ U) (patch K a f) := by
  intro y hy z hz e
  by_cases ky : y ∈ K
  · rw [patch_in ky]
    by_cases kz : z ∈ K
    · rw [patch_in kz]
      exact fun he => e.ne (ha.inj y ky z kz he)
    rw [patch_out kz]
    exact fit y ky z ⟨e, (Finset.mem_union.mp hz).resolve_left kz⟩
  rw [patch_out ky]
  have uy := (Finset.mem_union.mp hy).resolve_left ky
  by_cases kz : z ∈ K
  · rw [patch_in kz]
    exact Ne.symm (fit z kz y ⟨e.symm, uy⟩)
  rw [patch_out kz]
  exact h y uy z ((Finset.mem_union.mp hz).resolve_left kz) e

variable {R : V → V → Prop}

lemma noCommon_outside (ht : u ∈ K) (h : ∀ p, R u p → f p ∉ L) : NoCommon R K L f :=
  fun _ hi => ⟨u,ht,fun p hp e => h p hp (e.symm ▸ hi)⟩

lemma noCommon_missing (ht : u ∈ K) (h : ∀ p, ¬ R u p) : NoCommon R K L f :=
  fun _ _ => ⟨u, ht, fun p hp => (h p hp).elim⟩

lemma noCommon_distinct (ho : OnePort R K) (hu : u ∈ K) (hv : v ∈ K)
    (hp : R u x) (hz : R v w) (hne : f x ≠ f w) : NoCommon R K L f := by
  intro i _
  by_cases h : f x = i
  · exact ⟨v, hv, fun p he eq => hne (h.trans ((congrArg f (ho v hv w p hz he)).trans eq).symm)⟩
  exact ⟨u, hu, fun p he eq => h ((congrArg f (ho u hu x p hp he)).trans eq)⟩

private lemma assign_lists (e : Fin (b + 1) ≃ K) (l : Fin (b + 1) ≃ L)
    (P : V → Fin r → Prop) (σ : Equiv.Perm (Fin (b + 1)))
    (ok : ∀ i, ¬ P (e i).1 (l (σ i)).1) :
    ∃ a : V → Fin r, Rainbow K L a ∧ ∀ t ∈ K, ¬ P t (a t) := by
  let a : V → Fin r := fun t => if h : t ∈ K then (l (σ (e.symm ⟨t,h⟩))).1 else (l 0).1
  have val : ∀ i, a (e i).1 = (l (σ i)).1 := by
    intro i
    simp only [a, (e i).2, ↓reduceDIte]
    change (l (σ (e.symm (e i)))).1 = _
    rw [e.symm_apply_apply]
  have rep : ∀ t ∈ K, ∃ i, (e i).1 = t := by
    intro t ht
    exact ⟨e.symm ⟨t,ht⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t,ht⟩)⟩
  refine ⟨a, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨i, rfl⟩ := rep t ht
    rw [val]; exact (l _).2
  · intro t ht z hz eq
    obtain ⟨i, rfl⟩ := rep t ht
    obtain ⟨j, rfl⟩ := rep z hz
    rw [val, val] at eq
    exact congrArg (fun k => (e k).1) (σ.injective (l.injective (Subtype.ext eq)))
  · intro i hi
    obtain ⟨j, hj⟩ := l.surjective ⟨i,hi⟩
    exact ⟨(e (σ.symm j)).1, (e _).2, by rw [val, σ.apply_symm_apply, hj]⟩
  · intro t ht
    obtain ⟨i, rfl⟩ := rep t ht
    rw [val]; exact ok i

private lemma list_bound (l : Fin (b + 1) ≃ L) (ho : OnePort R K)
    (f : V → Fin r) (ht : u ∈ K) :
    (Finset.univ.filter (fun i => ∃ p, R u p ∧ f p = (l i).1)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨p, hp, ep⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨z, hz, ez⟩ := (Finset.mem_filter.mp hj).2
  exact l.injective (Subtype.ext (ep.symm.trans ((congrArg f (ho u ht p z hp hz)).trans ez)))

end LocalCount
open LocalCount

/-- Restore one clique. Rainbow.proper gives the extension and
Rainbow.tally_patch gives the increment in each local class. -/
theorem lift_clique_step {V : Type} {r b : ℕ} {K : Finset V} {L : Finset (Fin r)}
    {R : V → V → Prop} {f : V → Fin r} (hb : 1 ≤ b)
    (hk : K.card = b + 1) (hl : L.card = b + 1) (ho : OnePort R K)
    (hn : NoCommon R K L f) :
    ∃ a : V → Fin r, Rainbow K L a ∧ Fits R K f a := by
  let e : Fin (b + 1) ≃ K := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hk])).symm
  let l : Fin (b + 1) ≃ L := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hl])).symm
  let P := fun t i => ∃ p, R t p ∧ f p = i
  let F := fun j => Finset.univ.filter (fun i => P (e j).1 (l i).1)
  obtain ⟨σ, hσ⟩ := exists_sdr_of_forbid_single hb F (fun j => list_bound l ho f (e j).2)
    (by
      intro i
      obtain ⟨t, ht, he⟩ := hn _ (l i).2
      obtain ⟨j, hj⟩ := e.surjective ⟨t,ht⟩
      refine ⟨j, fun h => ?_⟩
      obtain ⟨p, hp, eq⟩ := (Finset.mem_filter.mp h).2
      rw [hj] at hp
      exact he p hp eq)
  obtain ⟨a, ha, hav⟩ := assign_lists e l P σ (fun j h =>
    hσ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  exact ⟨a, ha, fun t ht p hp eq => hav t ht ⟨p, hp, eq.symm⟩⟩

/-- Extend a coloring of the surviving vertices across a clique and its
center. Either one member has no port of a local color or two ports have
different colors. The extension is unchanged off the restored set. -/
theorem lift_clique_single_step {V : Type} {r b : ℕ} {H : SimpleGraph V}
    {T U : Finset V} {x : V} {L : Finset (Fin r)} {f : V → Fin r}
    (hb : 1 ≤ b) (ct : T.card = b) (nx : x ∉ T) (hl : L.card = b+1)
    (hd : Disjoint (insert x T) U) (hf : ProperOn H U f)
    (one : OnePort (fun t p => H.Adj t p ∧ p ∈ U) (insert x T))
    (ports : (∃ t ∈ insert x T, ∀ p, H.Adj t p ∧ p ∈ U → f p ∉ L) ∨
      ∃ t ∈ insert x T, ∃ z ∈ insert x T, ∃ p ∈ U, ∃ v ∈ U,
        H.Adj t p ∧ H.Adj z v ∧ f p ≠ f v) :
    ∃ g : V → Fin r, (∀ z, z ∉ insert x T → g z = f z) ∧
      Rainbow (insert x T) L g ∧ ProperOn H (insert x T ∪ U) g ∧
      ∀ i ∈ L, tally (insert x T ∪ U) g i = tally U f i + 1 := by
  have nc : NoCommon (fun t p => H.Adj t p ∧ p ∈ U) (insert x T) L f := by
    rcases ports with ⟨t,ht,h⟩ | ⟨t,ht,z,hz,p,hp,v,hv,e,d,ne⟩
    · exact noCommon_outside ht h
    exact noCommon_distinct one ht hz ⟨e,hp⟩ ⟨d,hv⟩ ne
  have card : (insert x T).card = b+1 := by rw [Finset.card_insert_of_notMem nx,ct]
  obtain ⟨a,ha,ok⟩ := lift_clique_step hb card hl one nc
  refine ⟨patch (insert x T) a f,fun _ hz => patch_out hz,⟨?_,?_,?_⟩,
    ha.proper hf ok,ha.tally_patch hd f⟩
  · intro t ht
    rw [patch_in ht]
    exact ha.mem _ ht
  · intro t ht z hz e
    rw [patch_in ht,patch_in hz] at e
    exact ha.inj _ ht _ hz e
  · intro i hi
    obtain ⟨t,ht,h⟩ := ha.onto _ hi
    exact ⟨t,ht,(patch_in ht).trans h⟩

/-- A single assignment works on both boundaries. The exceptional lists
are confined to neighbors of the one vertex changing color. -/
theorem lift_clique_common_step {V : Type} {r b : ℕ} {K : Finset V} {L : Finset (Fin r)}
    {R : V → V → Prop} {f g : V → Fin r} {w : V}
    (hb : 3 ≤ b) (hk : K.card = b + 1) (hl : L.card = b + 1) (ho : OnePort R K)
    (hn : NoCommon R K L f) (hm : NoCommon R K L g)
    (diff : ∀ p, p ≠ w → f p = g p) (hw : (K.filter (fun t => R t w)).card ≤ b - 1) :
    ∃ a : V → Fin r, Rainbow K L a ∧ Fits R K f a ∧ Fits R K g a := by
  let e : Fin (b + 1) ≃ K := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hk])).symm
  let l : Fin (b + 1) ≃ L := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hl])).symm
  let B := fun (h : V → Fin r) t i => ∃ p, R t p ∧ h p = i
  let P := fun t i => B f t i ∨ B g t i
  let F := fun j => Finset.univ.filter (fun i => P (e j).1 (l i).1)
  have hc : ∀ j, (F j).card ≤ 2 := by
    intro j
    have sub : F j ⊆ (Finset.univ.filter fun i => B f (e j).1 (l i).1) ∪
        (Finset.univ.filter fun i => B g (e j).1 (l i).1) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (list_bound l ho f (e j).2) (list_bound l ho g (e j).2)))
  have ht : (Finset.univ.filter (fun j => (F j).card = 2)).card ≤ b - 1 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun j => (e j).1) ?_ ?_) hw
    · intro j hj
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(e j).2, ?_⟩)
      by_contra h
      have sub : F j ⊆ Finset.univ.filter (fun i => B f (e j).1 (l i).1) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (Finset.mem_filter.mp hi).2 with z | ⟨p, hp, eq⟩
        · exact z
        exact ⟨p,hp,(diff p (fun he => h (he ▸ hp))).trans eq⟩
      have h1 := (Finset.card_le_card sub).trans (list_bound l ho f (e j).2)
      omega
    · exact @fun _ _ _ _ h => e.injective (Subtype.ext h)
  have hall : ∀ i, ∃ j, i ∉ F j := by
    intro i
    have h : ∃ t ∈ K, ¬ P t (l i).1 := by
      by_cases hwf : f w = (l i).1
      · obtain ⟨t, ht', h⟩ := hn _ (l i).2
        refine ⟨t, ht', ?_⟩
        rintro (⟨p,hp,hp'⟩ | ⟨p,hp,hp'⟩)
        · exact h p hp hp'
        apply h p hp
        by_cases eq : p = w
        · rw [eq, hwf]
        exact (diff p eq).trans hp'
      · obtain ⟨t, ht', h⟩ := hm _ (l i).2
        refine ⟨t, ht', ?_⟩
        rintro (⟨p,hp,hp'⟩ | ⟨p,hp,hp'⟩)
        · have ne : p ≠ w := fun eq => hwf (eq ▸ hp')
          exact h p hp ((diff p ne).symm.trans hp')
        exact h p hp hp'
    obtain ⟨t, ht', h⟩ := h
    obtain ⟨j, hj⟩ := e.surjective ⟨t,ht'⟩
    exact ⟨j, fun h' => h (by have z := (Finset.mem_filter.mp h').2; rwa [hj] at z)⟩
  obtain ⟨σ,hσ⟩ := exists_sdr_of_forbid_common hb F hc ht hall
  obtain ⟨a, ha, hav⟩ := assign_lists e l P σ (fun j h =>
    hσ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  exact ⟨a, ha, fun t ht' p hp eq => hav t ht' (Or.inl ⟨p,hp,eq.symm⟩),
    fun t ht' p hp eq => hav t ht' (Or.inr ⟨p,hp,eq.symm⟩)⟩

namespace LocalCount
open SingleClass

variable {V : Type} {r s b q : ℕ} {G H J : SimpleGraph V}
  {C D T A B U W K : Finset V} {u v w x y z : V} {f : V → Fin b}

lemma diff_union (sub : T ⊆ D) : (D \ T) ∪ T = D := by
  ext i
  rw [Finset.mem_union,Finset.mem_sdiff]
  by_cases hi : i ∈ T
  · exact iff_of_true (Or.inr hi) (sub hi)
  simp [hi]

lemma split_deg [Fintype V] [DecidableRel H.Adj] (sub : T ⊆ D) (v : V) :
    degIn H (D \ T) v + degIn H T v = degIn H D v := by
  have hd : Disjoint (D \ T) T := Finset.disjoint_left.mpr @fun _ h => (Finset.mem_sdiff.mp h).2
  rw [← degIn_union_disjoint H hd, diff_union sub]

lemma drop_deg [Fintype V] [DecidableRel H.Adj] (hx : x ∈ D) (e : H.Adj v x) :
    degIn H (D.erase x) v + 1 = degIn H D v := by
  have eq : N_in H (D.erase x) v = (N_in H D v).erase x := by
    ext a; simp [mem_N_in, and_left_comm]
  unfold degIn
  rw [eq, Finset.card_erase_add_one (mem_N_in.mpr ⟨e,hx⟩)]

lemma add_deg [Fintype V] [DecidableRel H.Adj] (D : Finset V) (x v : V) :
    degIn H (insert x D) v ≤ degIn H D v + 1 := by
  have sub : N_in H (insert x D) v ⊆ insert x (N_in H D v) := by
    intro a ha
    obtain ⟨e,h⟩ := mem_N_in.mp ha
    exact Finset.mem_insert.mpr ((Finset.mem_insert.mp h).imp_right (fun h' => mem_N_in.mpr ⟨e,h'⟩))
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le ..)

lemma plus_deg [Fintype V] [DecidableRel H.Adj] (hx : x ∉ D) (e : H.Adj v x) :
    degIn H (insert x D) v = degIn H D v + 1 := by
  have h := drop_deg (Finset.mem_insert_self x D) e
  have eq : (insert x D).erase x = D := by
    ext a
    by_cases hax : a = x
    · subst a; simp [hx]
    simp [hax]
  rw [eq] at h
  exact h.symm

lemma deg_card [Fintype V] [DecidableRel H.Adj] : degIn H D v ≤ D.card :=
  Finset.card_le_card @fun _ h => (mem_N_in.mp h).2

lemma color_onto (hc : T.card = b) (hf : ∀ a ∈ T, ∀ z ∈ T, f a = f z → a = z)
    (i : Fin b) : ∃ a ∈ T, f a = i := by
  have inj : Set.InjOn f (T : Set V) := @fun a ha z hz => hf a ha z hz
  have eq : T.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn inj,hc,Finset.card_univ,Fintype.card_fin]
  exact Finset.mem_image.mp (by rw [eq]; exact Finset.mem_univ i)

lemma free_color (h : T.card < b) (f : V → Fin b) : ∃ i, ∀ a ∈ T, f a ≠ i := by
  by_contra hn
  have sub : Finset.univ ⊆ T.image f := by
    intro i _
    by_contra hi
    exact hn ⟨i, fun a ha e => hi (Finset.mem_image.mpr ⟨a,ha,e⟩)⟩
  have := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

def ExactOn (H : SimpleGraph V) (D : Finset V) (q : ℕ) (f : V → Fin b) :=
  ProperOn H D f ∧ ∀ i, tally D f i = q

lemma insert_color_spec [Fintype V] [DecidableRel H.Adj] (h : ProperOn H D f) (nx : x ∉ D)
    (i : Fin b) (hi : ∀ a ∈ N_in H D x, f a ≠ i) :
    ∃ g : V → Fin b, ProperOn H (insert x D) g ∧ g x = i ∧
      ∀ j, tally (insert x D) g j = tally D f j + if i = j then 1 else 0 := by
  let g := patch {x} (fun _ => i) f
  have gx : g x = i := patch_in (Finset.mem_singleton_self _)
  have gd : ∀ a ∈ D, g a = f a := fun a ha =>
    patch_out (fun he => nx ((Finset.mem_singleton.mp he) ▸ ha))
  refine ⟨g, ?_, gx, fun j => ?_⟩
  · intro a ha z hz e
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (e.ne rfl).elim
      · rw [gx, gd z hz']; exact Ne.symm (hi _ (mem_N_in.mpr ⟨e,hz'⟩))
    · rcases Finset.mem_insert.mp hz with rfl | hz'
      · rw [gx, gd a ha']; exact hi _ (mem_N_in.mpr ⟨e.symm,ha'⟩)
      · rw [gd a ha', gd z hz']; exact h a ha' z hz' e
  · rw [← tally_congr gd,tally_insert nx,gx]

lemma insert_color [Fintype V] [DecidableRel H.Adj] (h : ProperOn H D f) (nx : x ∉ D)
    (i : Fin b) (hi : ∀ a ∈ N_in H D x, f a ≠ i) :
    ∃ g : V → Fin b, ProperOn H (insert x D) g ∧
      ∀ j, tally (insert x D) g j = tally D f j + if i = j then 1 else 0 := by
  obtain ⟨g,hg,_,sz⟩ := insert_color_spec h nx i hi
  exact ⟨g,hg,sz⟩

section Finite
variable [Fintype V] [DecidableRel H.Adj] [DecidableRel J.Adj] [DecidableRel G.Adj]

omit [Fintype V] in
lemma tally_restrict (D : Finset V) (f : V → Fin b) (i : Fin b) :
    (colorClass (fun a : (D : Set V) => f a.1) i).card = tally D f i := by
  refine Finset.card_bij (fun a _ => a.1)
    (fun a ha => Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_
  intro a ha
  exact ⟨⟨a,(Finset.mem_filter.mp ha).1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩, rfl⟩

omit [Fintype V] [DecidableRel H.Adj] in
lemma exact_of_balance (hb : 0 < b) (hc : D.card = b * q)
    (h : EquitablyColorableFin (H.induce (D : Set V)) b) :
    ∃ f : V → Fin b, ExactOn H D q f := by
  obtain ⟨g,hg⟩ := h
  have he := isEqualColoring_of_equitablyColorableFin hb
    (by simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact hc) (s := q) hg
  let f : V → Fin b := fun a => if ha : a ∈ D then g ⟨a,ha⟩ else ⟨0,hb⟩
  have val : ∀ (a : V) (ha : a ∈ D), f a = g ⟨a,ha⟩ := by
    intro a ha
    simp [f, ha]
  refine ⟨f, fun a ha z hz e => ?_, fun i => ?_⟩
  · rw [val a ha, val z hz]; exact he.1 _ _ e
  · rw [← tally_restrict]
    have eq : (fun a : (D : Set V) => f a.1) = g := funext fun a => val _ a.2
    rw [eq, he.2]

omit [Fintype V] [DecidableRel H.Adj] in
lemma ExactOn.balanced (h : ExactOn H D q f) :
    EquitablyColorableFin (H.induce (D : Set V)) b := by
  refine ⟨fun a => f a.1, fun a z => h.1 a a.2 z z.2, fun i j => ?_⟩
  change (colorClass (fun a : (D : Set V) => f a.1) i).card ≤
    (colorClass (fun a : (D : Set V) => f a.1) j).card + 1
  rw [tally_restrict, tally_restrict, h.2, h.2]; omega

def CleanOn (H : SimpleGraph V) (D : Finset V) (b : ℕ) :=
  ∀ k : (H.induce (D : Set V)).ConnectedComponent,
    ¬ IsExceptionalBicliqueAt b ((H.induce (D : Set V)).induce k.supp)

def OreOn (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V) (b : ℕ) :=
  ∀ a ∈ D, ∀ z ∈ D, H.Adj a z → degIn H D a + degIn H D z ≤ 2 * b

lemma OreOn.induced (h : OreOn H D b) :
    HasOreDegreeLe (H.induce (D : Set V)) (2 * b) := by
  intro a z e
  rw [degree_induce_eq_degIn, degree_induce_eq_degIn]
  exact h _ a.2 _ z.2 e

omit [Fintype V] [DecidableRel H.Adj] in
lemma ProperOn.colorable (h : ProperOn H D f) : (H.induce (D : Set V)).Colorable b := by
  refine ⟨Coloring.mk (fun a : (D : Set V) => f a.1) ?_⟩
  intro a z e
  exact h _ a.2 _ z.2 e

private lemma iso_balance {α β : Type} [Fintype α] [i : Fintype β]
    {P : SimpleGraph α} {Q : SimpleGraph β} (e : P ≃g Q) {j : Fintype β}
    (h : @EquitablyColorableFin β j Q b) : EquitablyColorableFin P b := by
  have eq : j = i := Subsingleton.elim _ _
  subst eq
  exact equitablyColorableFin_of_iso e h

lemma balance_sub (m : IsMinCounterexample r s G) (hb : 2 ≤ b) (br : b < r)
    (ho : OreOn H D b) (hp : ProperOn H D f) (hc : CleanOn H D b) (sub : U ⊆ D) :
    EquitablyColorableFin (H.induce (U : Set V)) b := by
  let S : Set (D : Set V) := {a | a.1 ∈ U}
  let e : H.induce (U : Set V) ≃g (H.induce (D : Set V)).induce S :=
    { toFun := fun a => ⟨⟨a.1,sub a.2⟩,a.2⟩
      invFun := fun a => ⟨a.1.1,a.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  exact iso_balance e (balance_induce_clean m _ hb br ho.induced hp.colorable hc S)

/-- The two shores of a hypothetical exceptional component. -/
structure Block (H : SimpleGraph V) (D : Finset V) (b : ℕ) (A B : Finset V) : Prop where
  left : A ⊆ D
  right : B ⊆ D
  odd : Odd A.card
  pos : 1 ≤ A.card
  pos' : 1 ≤ B.card
  size : A.card + B.card = 2 * b
  cross : ∀ a ∈ A, ∀ j ∈ B, H.Adj a j

omit [Fintype V] [DecidableRel H.Adj] in
lemma of_unclean (hn : ¬ CleanOn H D b) : ∃ A B, Block H D b A B := by
  unfold CleanOn at hn
  push Not at hn
  obtain ⟨k,m,hm,hp,hl,⟨e⟩⟩ := hn
  let a := fun i : Fin m => (e.symm (.inl i)).1.1
  let z := fun i : Fin (2*b-m) => (e.symm (.inr i)).1.1
  have ai : Function.Injective a := fun _ _ h =>
    Sum.inl.inj (e.symm.injective (Subtype.ext (Subtype.ext h)))
  have zi : Function.Injective z := fun _ _ h =>
    Sum.inr.inj (e.symm.injective (Subtype.ext (Subtype.ext h)))
  have ac : (Finset.univ.image a).card = m := by
    rw [Finset.card_image_of_injective _ ai, Finset.card_univ, Fintype.card_fin]
  have zc : (Finset.univ.image z).card = 2*b-m := by
    rw [Finset.card_image_of_injective _ zi, Finset.card_univ, Fintype.card_fin]
  refine ⟨Finset.univ.image a, Finset.univ.image z, ?_, ?_, by rw [ac]; exact hm,
    by rw [ac]; omega, by rw [zc]; omega,
    by rw [ac,zc]; omega, ?_⟩
  · intro p hp'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp'
    exact (e.symm (.inl i)).1.2
  · intro p hp'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp'
    exact (e.symm (.inr i)).1.2
  · intro p hp' t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact e.symm.map_adj_iff.mpr (show (completeBipartiteGraph (Fin m) (Fin (2*b-m))).Adj
      (.inl i) (.inr j) by simp)

lemma Block.impossible (h : Block H D b A B) (ho : OreOn H D b) (hc : CleanOn H D b) :
    False := by
  have sz := h.size
  have p := h.pos
  have p' := h.pos'
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let l : Fin (2*b-A.card) ≃ B := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe]; omega)).symm
  let P := completeBipartiteGraph (Fin A.card) (Fin (2*b-A.card))
  let g : P →g H.induce (D : Set V) :=
    { toFun := Sum.elim (fun i => ⟨(e i).1,h.left (e i).2⟩) (fun j => ⟨(l j).1,h.right (l j).2⟩)
      map_rel' := by
        rintro (i|j) (k|t) he
        · simp [P] at he
        · exact h.cross _ (e i).2 _ (l t).2
        · exact (h.cross _ (e k).2 _ (l j).2).symm
        · simp [P] at he }
  have inj : Function.Injective g := by
    rintro (i|j) (k|t) he
    · have hval : (e i).1 = (e k).1 := congrArg (fun z : (D : Set V) => z.1) he
      exact congrArg Sum.inl (e.injective (Subtype.ext hval))
    · exact ((h.cross _ (e i).2 _ (l t).2).ne (congrArg Subtype.val he)).elim
    · exact ((h.cross _ (e k).2 _ (l j).2).ne (congrArg Subtype.val he.symm)).elim
    · have hval : (l j).1 = (l t).1 := congrArg (fun z : (D : Set V) => z.1) he
      exact congrArg Sum.inr (l.injective (Subtype.ext hval))
  obtain ⟨k,_,⟨iso⟩⟩ := saturated_subgraph_is_component ho.induced
    (completeBipartiteGraph_connected (show 0 < A.card by omega) (show 0 < 2*b-A.card by omega))
    (by rintro (i|j)
        · rw [degree_completeBipartiteGraph_inl]; omega
        · rw [degree_completeBipartiteGraph_inr]; omega)
    (by rintro (i|j) (k|t) he
        · simp at he
        · rw [degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr]; omega
        · rw [degree_completeBipartiteGraph_inr, degree_completeBipartiteGraph_inl]; omega
        · simp at he) g inj
  exact hc k ⟨_,h.odd,p,by omega,⟨iso⟩⟩

lemma Block.tight (h : Block H D b A B) (ho : OreOn H D b) (hu : u ∈ A) (hv : v ∈ B) :
    N_in H D u = B ∧ N_in H D v = A := by
  have sub : B ⊆ N_in H D u := @fun _ hz => mem_N_in.mpr ⟨h.cross _ hu _ hz,h.right hz⟩
  have sub' : A ⊆ N_in H D v := @fun _ hz => mem_N_in.mpr ⟨(h.cross _ hz _ hv).symm,h.left hz⟩
  have hc := Finset.card_le_card sub
  have hd := Finset.card_le_card sub'
  have hi := ho _ (h.left hu) _ (h.right hv) (h.cross _ hu _ hv)
  have hs := h.size
  unfold degIn at hi
  exact ⟨(Finset.eq_of_subset_of_card_le sub (by omega)).symm,
    (Finset.eq_of_subset_of_card_le sub' (by omega)).symm⟩

omit [DecidableRel J.Adj] in
lemma Block.fresh (h : Block J U b A B) (ho : OreOn H D b) (hc : CleanOn H D b)
    (sub : U ⊆ D) : ∃ a ∈ A, ∃ z ∈ B, ¬ H.Adj a z := by
  by_contra hn
  exact Block.impossible (H := H) (A := A) (B := B)
    ⟨h.left.trans sub,h.right.trans sub,h.odd,h.pos,h.pos',h.size,
      fun a ha z hz => byContradiction fun he => hn ⟨a,ha,z,hz,he⟩⟩ ho hc

end Finite

/-- Add a single undirected edge, retaining it if already present. -/
def joinPort (H : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a z := H.Adj a z ∨ (a ≠ z ∧ ((a = u ∧ z = v) ∨ (a = v ∧ z = u)))
  symm := ⟨by
    rintro a z (e | ⟨ne, h | h⟩)
    · exact Or.inl e.symm
    · exact Or.inr ⟨Ne.symm ne, Or.inr ⟨h.2,h.1⟩⟩
    · exact Or.inr ⟨Ne.symm ne, Or.inl ⟨h.2,h.1⟩⟩⟩
  loopless := ⟨fun _ e => e.elim (fun h => h.ne rfl) (fun h => h.1 rfl)⟩

lemma join_old (e : (joinPort H u v).Adj x y) (h : x ≠ u ∨ y ≠ v)
    (k : x ≠ v ∨ y ≠ u) : H.Adj x y := by
  rcases e with e | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact e
  · exact (h.elim (· rfl) (· rfl)).elim
  · exact (k.elim (· rfl) (· rfl)).elim

structure PortPair (H : SimpleGraph V) (D T : Finset V) (f : V → Fin b)
    (t p t' p' : V) : Prop where
  ht : t ∈ T
  hp : p ∈ D \ T
  ht' : t' ∈ T
  hp' : p' ∈ D \ T
  tt : t ≠ t'
  diff : f p ≠ f p'
  e : H.Adj t p
  e' : H.Adj t' p'

lemma PortPair.ne {a z : V} (h : PortPair H D T f a u z v) : u ≠ v :=
  fun eq => h.diff (congrArg f eq)

lemma PortPair.proper {a z : V} (h : PortPair H D T f a u z v) (hp : ProperOn H D f) :
    ProperOn (joinPort H u v) (D \ T) f := by
  intro p hp' l hl e
  rcases e with e | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hp _ (Finset.mem_sdiff.mp hp').1 _ (Finset.mem_sdiff.mp hl).1 e
  · exact h.diff
  · exact Ne.symm h.diff

section Ports
variable [Fintype V] [DecidableRel H.Adj]
  {a z : V} {ε : V → ℤ}

/-- The degree bound on D is carried across a deletion even for a vertex
losing its last contact. The port bound follows from regularity of its supplier. -/
structure PortBounds (H : SimpleGraph V) [DecidableRel H.Adj] (D T : Finset V)
    (b : ℕ) (ε : V → ℤ) : Prop where
  sub : T ⊆ D
  bound : ∀ p ∈ D, (degIn H D p : ℤ) ≤ (b : ℤ) + ε p
  sign : ∀ p ∈ D, ∀ l ∈ D, H.Adj p l → ε p + ε l ≤ 0
  end_le : ∀ t ∈ T, ∀ p ∈ D \ T, H.Adj t p → ε p ≤ 0

lemma ore_of_bound (bd : ∀ p ∈ D, (degIn H D p : ℤ) ≤ (b : ℤ) + ε p)
    (sg : ∀ p ∈ D, ∀ l ∈ D, H.Adj p l → ε p + ε l ≤ 0) : OreOn H D b := by
  intro p hp l hl e
  have := bd p hp
  have := bd l hl
  have := sg p hp l hl e
  omega

lemma PortPair.gain (h : PortPair H D T f a u z v) (p : V) :
    degIn (joinPort H u v) (D \ T) p ≤ degIn H (D \ T) p + 1 := by
  let l := if p = u then v else u
  have sub : N_in (joinPort H u v) (D \ T) p ⊆ insert l (N_in H (D \ T) p) := by
    intro i hi
    obtain ⟨e,hi⟩ := mem_N_in.mp hi
    rcases e with e | ⟨_,⟨ep,ei⟩ | ⟨ep,ei⟩⟩
    · exact Finset.mem_insert.mpr (Or.inr (mem_N_in.mpr ⟨e,hi⟩))
    · exact Finset.mem_insert.mpr (Or.inl (by simp [l,ep,ei]))
    · have ne : p ≠ u := fun eq => h.ne (eq.symm.trans ep)
      exact Finset.mem_insert.mpr (Or.inl (by simp [l,ne,ei]))
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le ..)

lemma PortPair.unchanged (_h : PortPair H D T f a u z v) (nu : w ≠ u) (nv : w ≠ v) :
    degIn (joinPort H u v) (D \ T) w ≤ degIn H (D \ T) w := by
  exact Finset.card_le_card @fun _ hi =>
    mem_N_in.mpr ⟨join_old (mem_N_in.mp hi).1 (Or.inl nu) (Or.inl nv), (mem_N_in.mp hi).2⟩

lemma PortPair.nonincrease (h : PortPair H D T f a u z v) (sub : T ⊆ D) (p : V) :
    degIn (joinPort H u v) (D \ T) p ≤ degIn H D p := by
  have sp := split_deg (H := H) sub p
  have hg := h.gain p
  by_cases hu : p = u
  · subst p; have := deg_pos h.ht h.e.symm; omega
  by_cases hv : p = v
  · subst p; have := deg_pos h.ht' h.e'.symm; omega
  exact (h.unchanged hu hv).trans (subdeg Finset.sdiff_subset)

lemma PortPair.sign (h : PortPair H D T f a u z v) (k : PortBounds H D T b ε) :
    ∀ p ∈ D \ T, ∀ l ∈ D \ T, (joinPort H u v).Adj p l → ε p + ε l ≤ 0 := by
  intro p hp l hl e
  have := k.end_le _ h.ht _ h.hp h.e
  have := k.end_le _ h.ht' _ h.hp' h.e'
  rcases e with e | ⟨_,⟨ep,el⟩ | ⟨ep,el⟩⟩
  · exact k.sign _ (Finset.mem_sdiff.mp hp).1 _ (Finset.mem_sdiff.mp hl).1 e
  · rw [ep,el]; omega
  · rw [ep,el]; omega

lemma PortPair.bound (h : PortPair H D T f a u z v) (k : PortBounds H D T b ε) :
    ∀ p ∈ D \ T, (degIn (joinPort H u v) (D \ T) p : ℤ) ≤ (b : ℤ) + ε p := by
  intro p hp
  have := h.nonincrease k.sub p
  have := k.bound _ (Finset.mem_sdiff.mp hp).1
  omega

/-- If the first edge fails, the offending component is balanced. All
its vertices are tight, so none could have lost a second incidence. -/
structure ObstructionSet (H : SimpleGraph V) [DecidableRel H.Adj] (D T : Finset V)
    (b : ℕ) (ε : V → ℤ) (p l : V) (W : Finset V) : Prop where
  ge : 3 ≤ b
  odd : Odd b
  first : p ∈ W
  second : l ∈ W
  sub : W ⊆ D \ T
  tight : ∀ i ∈ W, ε i = 0 ∧ degIn H D i = b ∧ degIn (joinPort H p l) (D \ T) i = b
  closed : ∀ i ∈ W, ∀ j ∈ D \ T, H.Adj i j → j ∈ W
  square : ∃ i ∈ D \ T, ∃ j ∈ D \ T, H.Adj p i ∧ H.Adj i j ∧ H.Adj j l

omit [Fintype V] [DecidableRel H.Adj] in
private lemma square_aux (h : Block (joinPort H u v) U b A B)
    (hu : u ∈ A) (hv : v ∈ B) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    ∃ i ∈ U, ∃ j ∈ U, H.Adj u i ∧ H.Adj i j ∧ H.Adj j v := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (B.erase v).card by
    have := Finset.card_erase_add_one hv; omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (A.erase u).card by
    have := Finset.card_erase_add_one hu; omega)
  obtain ⟨iv,ib⟩ := Finset.mem_erase.mp hi
  obtain ⟨ju,ja⟩ := Finset.mem_erase.mp hj
  have uv := (h.cross _ hu _ hv).ne
  exact ⟨i,h.right ib,j,h.left ja,
    join_old (h.cross _ hu _ ib) (Or.inr iv) (Or.inl uv),
    (join_old (h.cross _ ja _ ib) (Or.inl ju) (Or.inl (h.cross _ ja _ hv).ne)).symm,
    join_old (h.cross _ ja _ hv) (Or.inl ju) (Or.inr (Ne.symm uv))⟩

private lemma bad_ports_aux (p : PortPair H D T f a u z v) (k : PortBounds H D T b ε)
    (hb : 2 ≤ b) (h : Block (joinPort H u v) (D \ T) b A B)
    (hu : u ∈ A) (hv : v ∈ B) : ObstructionSet H D T b ε u v (A ∪ B) := by
  have ho := ore_of_bound (p.bound k) (p.sign k)
  have hs := h.size
  have ca : A.card = b ∧ B.card = b := by
    have h1 := p.bound k u p.hp
    have h2 := p.bound k v p.hp'
    have := k.end_le _ p.ht _ p.hp p.e
    have := k.end_le _ p.ht' _ p.hp' p.e'
    unfold degIn at h1 h2
    rw [(h.tight ho hu hv).1] at h1
    rw [(h.tight ho hu hv).2] at h2
    omega
  have odd : Odd b := ca.1 ▸ h.odd
  have ge : 3 ≤ b := by obtain ⟨n,hn⟩ := odd; omega
  have end0 : ε u = 0 ∧ ε v = 0 := by
    have h1 := p.bound k u p.hp
    have h2 := p.bound k v p.hp'
    have := p.sign k u p.hp v p.hp' (h.cross _ hu _ hv)
    unfold degIn at h1 h2
    rw [(h.tight ho hu hv).1] at h1
    rw [(h.tight ho hu hv).2] at h2
    omega
  have sub : A ∪ B ⊆ D \ T := @fun _ hi =>
    (Finset.mem_union.mp hi).elim (fun ha => h.left ha) (fun hb' => h.right hb')
  refine ⟨ge,odd,Finset.mem_union_left _ hu,Finset.mem_union_right _ hv,sub,?_,?_,
    square_aux h hu hv (by omega) (by omega)⟩
  · intro i hi
    have hdeg : degIn (joinPort H u v) (D \ T) i = b ∧ ε i ≤ 0 := by
      rcases Finset.mem_union.mp hi with ha | hb'
      · have := p.sign k _ (h.left ha) v p.hp' (h.cross _ ha _ hv)
        exact ⟨by rw [degIn,(h.tight ho ha hv).1,ca.2],by omega⟩
      have := p.sign k u p.hp _ (h.right hb') (h.cross _ hu _ hb')
      exact ⟨by rw [degIn,(h.tight ho hu hb').2,ca.1],by omega⟩
    have := p.nonincrease k.sub i
    have := k.bound _ (Finset.mem_sdiff.mp (sub hi)).1
    omega
  · intro i hi j hj e
    have mem : j ∈ N_in (joinPort H u v) (D \ T) i := mem_N_in.mpr ⟨Or.inl e,hj⟩
    rcases Finset.mem_union.mp hi with ha | hb'
    · rw [(h.tight ho ha hv).1] at mem; exact Finset.mem_union_right _ mem
    rw [(h.tight ho hu hb').2] at mem; exact Finset.mem_union_left _ mem

lemma PortPair.bad (p : PortPair H D T f a u z v) (k : PortBounds H D T b ε)
    (hb : 2 ≤ b) (hc : CleanOn H D b) (hn : ¬ CleanOn (joinPort H u v) (D \ T) b) :
    ∃ W, ObstructionSet H D T b ε u v W := by
  obtain ⟨A,B,h⟩ := of_unclean hn
  obtain ⟨i,hi,j,hj,ne⟩ := h.fresh (ore_of_bound k.bound k.sign) hc Finset.sdiff_subset
  rcases h.cross i hi j hj with e | ⟨_,⟨ei,ej⟩ | ⟨ei,ej⟩⟩
  · exact (ne e).elim
  · exact ⟨_,bad_ports_aux p k hb h (ei ▸ hi) (ej ▸ hj)⟩
  · have rev : Block (joinPort H u v) (D \ T) b B A := by
      refine ⟨h.right,h.left,?_,h.pos',h.pos,by rw [add_comm,h.size],
        fun t ht l hl => (h.cross _ hl _ ht).symm⟩
      obtain ⟨n,hn'⟩ := h.odd
      have := h.size
      have := h.pos'
      exact ⟨b-n-1, by omega⟩
    exact ⟨_,bad_ports_aux p k hb rev (ej ▸ hj) (ei ▸ hi)⟩

lemma ObstructionSet.outside (o : ObstructionSet H D T b ε u v W)
    (p : PortPair H D T f a u z v) (sub : T ⊆ D)
    (ht : x ∈ T) (ne : x ≠ a) (ne' : x ≠ z) (e : H.Adj x y) : y ∉ W := by
  intro hy
  have h := o.tight y hy
  have sp := split_deg (H := H) sub y
  have hg := p.gain y
  have he := deg_pos ht e.symm
  have hle : degIn H T y ≤ 1 := by omega
  by_cases yu : y = u
  · subst y; exact ne (unique hle ht e.symm p.ht p.e.symm)
  by_cases yv : y = v
  · subst y; exact ne' (unique hle ht e.symm p.ht' p.e'.symm)
  have := p.unchanged yu yv
  omega

lemma ObstructionSet.bridge (o : ObstructionSet H D T b ε u v W)
    (k : PortBounds H D T b ε) (hc : CleanOn H D b)
    (p : PortPair H D T f a x z y) (hx : x ∈ W) (hy : y ∉ W) :
    CleanOn (joinPort H x y) (D \ T) b := by
  by_contra hn
  obtain ⟨_,o'⟩ := p.bad k (by have := o.ge; omega) hc hn
  obtain ⟨i,hi,j,hj,e₁,e₂,e₃⟩ := o'.square
  exact hy (o.closed _ (o.closed _ (o.closed _ hx _ hi e₁) _ hj e₂) _ p.hp' e₃)

lemma choose_ports (k : PortBounds H D T b ε) (hb : 2 ≤ b) (hc : CleanOn H D b)
    (hp : ProperOn H D f) (ct : T.card = b)
    (cl : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → H.Adj i j)
    (full : ∀ i ∈ T, ∃ p ∈ D \ T, H.Adj i p) :
    ∃ a u z v, PortPair H D T f a u z v ∧ CleanOn (joinPort H u v) (D \ T) b := by
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨u, hu, et⟩ := full t ht
  obtain ⟨z, hz, eq⟩ := color_onto ct (f := f) (fun i hi j hj he => byContradiction
    fun ne => hp _ (k.sub hi) _ (k.sub hj) (cl _ hi _ hj ne) he) (f u)
  obtain ⟨v, hv, ez⟩ := full z hz
  have tz : t ≠ z := fun e => hp _ (k.sub ht) _ (Finset.mem_sdiff.mp hu).1 et
    ((congrArg f e).trans eq)
  have p : PortPair H D T f t u z v :=
    ⟨ht,hu,hz,hv,tz,fun e => hp _ (k.sub hz) _ (Finset.mem_sdiff.mp hv).1 ez (eq.trans e),et,ez⟩
  by_cases h : CleanOn (joinPort H u v) (D \ T) b
  · exact ⟨_,_,_,_,p,h⟩
  obtain ⟨W,o⟩ := p.bad k hb hc h
  have z' := Finset.mem_erase.mpr ⟨Ne.symm tz,hz⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < ((T.erase t).erase z).card by
    have := Finset.card_erase_add_one ht
    have := Finset.card_erase_add_one z'
    have := o.ge
    omega)
  obtain ⟨iz,hi'⟩ := Finset.mem_erase.mp hi
  obtain ⟨it,hit⟩ := Finset.mem_erase.mp hi'
  obtain ⟨j,hj,e⟩ := full i hit
  have out := o.outside p k.sub hit it iz e
  by_cases he : f u = f j
  · have p' : PortPair H D T f z v i j :=
      ⟨hz,hv,hit,hj,Ne.symm iz,fun h' => p.diff (he.trans h'.symm),ez,e⟩
    exact ⟨_,_,_,_,p',o.bridge k hc p' o.second out⟩
  have p' : PortPair H D T f t u i j := ⟨ht,hu,hit,hj,Ne.symm it,he,et,e⟩
  exact ⟨_,_,_,_,p',o.bridge k hc p' o.first out⟩

end Ports

section Reduction

variable [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
  {c : V → Fin r} {S X I : Fin r} {R E M C₀ D₀ : Finset V}
  {l : List (CliqueStep V)} {L : Finset (Fin r)}

def marks (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) (S X : Fin r) :=
  (colorClass c X).filter (IsMovable G c S)

def palette (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) (S X : Fin r) :=
  insert X (inaccClasses G c S)

def zone (C D E : Finset V) := (C \ E) ∪ D

def record (H : SimpleGraph V) [DecidableRel H.Adj] (D T R : Finset V) (x : V) (b : ℕ) :=
  (D \ T).filter (fun w => w ∈ R ∨ (3 ≤ b ∧ b ≤ degIn H (insert x T) w))

structure Cut (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph V)
    (C D M : Finset V) (r b : ℕ) (x : V) (T : Finset V) : Prop where
  center : x ∈ C
  unmarked : x ∉ M
  regular : IsRegular G r x
  degree : degIn G D x = b + 1
  size : T.card = b
  sub : T ⊆ D
  solo : ∀ t ∈ T, N_in G C t = {x}
  clique : ∀ a ∈ T, ∀ j ∈ T, a ≠ j → H.Adj a j

/-- The graph update and the endpoints of the shortened path. -/
inductive PortUpdate (H : SimpleGraph V) [DecidableRel H.Adj] (D T : Finset V) (f : V → Fin b) :
    SimpleGraph V → Option (PortShortening V) → Prop
  | missing (t : V) (ht : t ∈ T) (hm : Misses H (D \ T) t) : PortUpdate H D T f H none
  | edge {firstT firstP secondT secondP : V}
      (pair : PortPair H D T f firstT firstP secondT secondP) :
      PortUpdate H D T f (joinPort H firstP secondP) (some ⟨firstT,firstP,secondT,secondP⟩)

def Boundary (H : SimpleGraph V) (U : Finset V) (t p : V) := H.Adj t p ∧ p ∈ U

/-- A certificate for a single replayable step. The old graph is retained
outside the optional edge, even at vertices which leave the active set. -/
structure Step (G : SimpleGraph V) [DecidableRel G.Adj] (r b : ℕ) (M C D : Finset V)
    (H : SimpleGraph V) [DecidableRel H.Adj] (J : SimpleGraph V) [DecidableRel J.Adj]
    (x : V) (T : Finset V) (o : Option (PortShortening V)) : Prop where
  cut : Cut G H C D M r b x T
  update : ∃ f : V → Fin b, ProperOn H D f ∧ PortUpdate H D T f J o
  old : H ≤ J
  centers : ∀ p ∈ C, ∀ i, J.Adj p i ↔ G.Adj p i
  nonincrease : ∀ p ∈ D \ T, degIn J (D \ T) p ≤ degIn H D p
  gain : ∀ p ∈ D \ T, degIn J (D \ T) p ≤ degIn H (D \ T) p + 1
  clean : CleanOn J (D \ T) b
  sign : ∀ p ∈ D \ T, ∀ i ∈ D \ T, J.Adj p i → epsInt G r p + epsInt G r i ≤ 0
  ports : OnePort (Boundary H (D \ T)) (insert x T)
  miss : ∀ t ∈ insert x T, Misses H (C.erase x) t
  different : ∀ {n : ℕ} (g : V → Fin n) (P : Finset (Fin n)), ProperOn J (D \ T) g →
    NoCommon (Boundary H (D \ T)) (insert x T) P g

inductive Trace (G : SimpleGraph V) [DecidableRel G.Adj] (r b : ℕ) (M C₀ D₀ : Finset V) :
    List (CliqueStep V) → Finset V → Finset V → SimpleGraph V → Finset V → Prop
  | start : Trace G r b M C₀ D₀ [] C₀ D₀ G ∅
  | snoc {cs : List (CliqueStep V)} {cent pay logs deleted : Finset V} {P Q : SimpleGraph V}
      [DecidableRel P.Adj] [DecidableRel Q.Adj] {i : V} {edgeData : Option (PortShortening V)}
      (prev : Trace G r b M C₀ D₀ cs cent pay P logs)
      (step : Step G r b M cent pay P Q i deleted edgeData) :
      Trace G r b M C₀ D₀ (cs ++ [⟨i,deleted,edgeData⟩]) (cent.erase i) (pay \ deleted) Q
        (record P pay deleted logs i b)

/-- A boundary coloring can be restored with a second coloring agreeing
everywhere except possibly at an unrecorded payer. E allows exported marks. -/
def Lifts (G H : SimpleGraph V) (C₀ D₀ C D M R : Finset V) (s q b : ℕ)
    (L : Finset (Fin r)) : Prop :=
  ∀ E ⊆ M, ∀ f g : V → Fin r, ProperOn H (zone C D E) f → ProperOn H (zone C D E) g →
    (f = g ∨ (3 ≤ b ∧ ∃ w ∈ D \ R, ∀ p, p ≠ w → f p = g p)) →
    ∃ a h : V → Fin r, ProperOn G (zone C₀ D₀ E) a ∧ ProperOn G (zone C₀ D₀ E) h ∧
      (∀ p ∈ zone C D E, a p = f p ∧ h p = g p) ∧
      (∀ p ∈ zone C₀ D₀ E, p ∉ zone C D E → a p ∈ L ∧ a p = h p) ∧
      (∀ i ∈ L, tally (zone C₀ D₀ E) a i + q = tally (zone C D E) f i + s)

lemma solo_edge (hs : N_in G C v = {x}) : G.Adj v x :=
  (mem_N_in.mp (by rw [hs]; exact Finset.mem_singleton_self _ : x ∈ N_in G C v)).1

lemma solo_only (hs : N_in G C v = {x}) (hy : y ∈ C) (e : G.Adj v y) : y = x :=
  Finset.mem_singleton.mp (hs ▸ mem_N_in.mpr ⟨e,hy⟩ : y ∈ ({x} : Finset V))

lemma solo_of_le (hx : x ∈ C) (e : G.Adj v x) (hl : degIn G C v ≤ 1) :
    N_in G C v = {x} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_N_in.mpr ⟨e,hx⟩,
    fun _ h => unique hl (mem_N_in.mp h).2 (mem_N_in.mp h).1 hx e⟩

variable {o : Option (PortShortening V)} [DecidableRel J.Adj]

lemma Step.partition (d : Step G r b M C D H J x T o) (hd : Disjoint C D) (he : E ⊆ M) :
    zone C D E = insert x T ∪ zone (C.erase x) (D \ T) E ∧
      Disjoint (insert x T) (zone (C.erase x) (D \ T) E) := by
  have hx := d.cut.center
  have hn : x ∉ E := fun h => d.cut.unmarked (he h)
  have nx := Finset.disjoint_left.mp hd hx
  constructor
  · ext p
    simp only [zone,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
    by_cases h : p = x
    · subst p; exact iff_of_true (Or.inl ⟨hx,hn⟩) (Or.inl (Or.inl rfl))
    by_cases ht : p ∈ T
    · exact iff_of_true (Or.inr (d.cut.sub ht)) (Or.inl (Or.inr ht))
    simp [h,ht]
  · rw [Finset.disjoint_left]
    intro p hp hz
    rcases Finset.mem_insert.mp hp with rfl | ht
    · rcases Finset.mem_union.mp hz with hc | hb
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hc).1).1 rfl
      exact nx (Finset.mem_sdiff.mp hb).1
    rcases Finset.mem_union.mp hz with hc | hb
    · exact Finset.disjoint_left.mp hd (Finset.mem_erase.mp (Finset.mem_sdiff.mp hc).1).2
        (d.cut.sub ht)
    exact (Finset.mem_sdiff.mp hb).2 ht

lemma Step.assign (d : Step G r b M C D H J x T o) (hb : 2 ≤ b) (hd : Disjoint C D)
    (hl : L.card = b + 1) {a g : V → Fin r}
    (ha : ProperOn J (D \ T) a) (hg : ProperOn J (D \ T) g)
    (diff : a = g ∨ (3 ≤ b ∧ ∃ w ∈ (D \ T) \ record H D T R x b, ∀ p, p ≠ w → a p = g p)) :
    ∃ h : V → Fin r, Rainbow (insert x T) L h ∧ Fits (Boundary H (D \ T)) (insert x T) a h ∧
      Fits (Boundary H (D \ T)) (insert x T) g h := by
  have ck : (insert x T).card = b+1 := by
    rw [Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hd d.cut.center
      (d.cut.sub h)), d.cut.size]
  rcases diff with rfl | ⟨hb3,w,hw,he⟩
  · obtain ⟨h,hh,ok⟩ := lift_clique_step (by omega) ck hl d.ports (d.different _ _ ha)
    exact ⟨h,hh,ok,ok⟩
  obtain ⟨hw',hn⟩ := Finset.mem_sdiff.mp hw
  have lt : ¬ b ≤ degIn H (insert x T) w := fun h =>
    hn (Finset.mem_filter.mpr ⟨hw',Or.inr ⟨hb3,h⟩⟩)
  refine lift_clique_common_step hb3 ck hl d.ports (d.different _ _ ha) (d.different _ _ hg) he ?_
  refine le_trans (b := degIn H (insert x T) w) ?_ (by omega)
  exact Finset.card_le_card @fun _ ht => mem_N_in.mpr
    ⟨(Finset.mem_filter.mp ht).2.1.symm,(Finset.mem_filter.mp ht).1⟩

lemma Step.restore (d : Step G r b M C D H J x T o) (hd : Disjoint C D) (he : E ⊆ M)
    {a g : V → Fin r} (ha : Rainbow (insert x T) L a)
    (hg : ProperOn J (zone (C.erase x) (D \ T) E) g)
    (fit : Fits (Boundary H (D \ T)) (insert x T) g a) :
    ProperOn H (zone C D E) (patch (insert x T) a g) := by
  rw [(d.partition hd he).1]
  refine ha.proper (fun i hi j hj e => hg i hi j hj (d.old e)) ?_
  intro t ht p hp
  rcases Finset.mem_union.mp hp.2 with hc | hl
  · exact (d.miss _ ht _ (Finset.mem_sdiff.mp hc).1 hp.1).elim
  exact fit t ht p ⟨hp.1,hl⟩

lemma Step.lifts (d : Step G r b M C D H J x T o) (hd : Disjoint C D)
    (hb : 2 ≤ b) (hl : L.card = b + 1)
    (prev : Lifts G H C₀ D₀ C D M R s (q+1) b L) :
    Lifts G J C₀ D₀ (C.erase x) (D \ T) M (record H D T R x b) s q b L := by
  intro E he a g ha hg diff
  have sub : D \ T ⊆ zone (C.erase x) (D \ T) E := @fun _ hz => Finset.mem_union_right _ hz
  obtain ⟨h,hh,fa,fg⟩ := d.assign hb hd hl (ha.mono sub) (hg.mono sub) diff
  let K := insert x T
  have eq : patch K h a = patch K h g ∨
      (3 ≤ b ∧ ∃ w ∈ D \ R, ∀ p, p ≠ w → patch K h a p = patch K h g p) := by
    rcases diff with rfl | ⟨hb3,w,hw,hw'⟩
    · exact Or.inl rfl
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hw
    refine Or.inr ⟨hb3,w,Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,
      fun hz => hn (Finset.mem_filter.mpr ⟨hw,Or.inl hz⟩)⟩,fun p hp => ?_⟩
    simp [patch,hw' p hp]
  obtain ⟨a',g',pa,pg,agree,new,sz⟩ := prev E he _ _ (d.restore hd he hh ha fa)
    (d.restore hd he hh hg fg) eq
  obtain ⟨part,dis⟩ := d.partition hd he
  refine ⟨a',g',pa,pg,?_,?_,?_⟩
  · intro p hp
    have np : p ∉ insert x T := fun h' => Finset.disjoint_left.mp dis h' hp
    obtain ⟨ap,gp⟩ := agree p (by rw [part]; exact Finset.mem_union_right _ hp)
    exact ⟨ap.trans (patch_out np),gp.trans (patch_out np)⟩
  · intro p hp hn
    by_cases h0 : p ∈ zone C D E
    · have hK : p ∈ insert x T := (Finset.mem_union.mp (part ▸ h0)).resolve_right hn
      obtain ⟨ap,gp⟩ := agree p h0
      rw [ap,gp,patch_in hK,patch_in hK]
      exact ⟨hh.mem _ hK,rfl⟩
    exact new p hp h0
  · intro i hi
    have hsz := sz i hi
    rw [part,hh.tally_patch dis a i hi] at hsz
    omega

end Reduction

end LocalCount

/-- Other accessible names which have no neighbor of the given vertex. -/
def missedOtherAcc {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (S X : Fin r) (v : V) : ℕ :=
  (((accClasses G c S).erase X).filter (fun i => Misses G (colorClass c i) v)).card

namespace LocalCount
open SingleClass

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {r s b q : ℕ} {c g : V → Fin r} {S I X Y : Fin r} {x v u w : V}

lemma memB : v ∈ Bset G c S ↔ c v ∉ accClasses G c S := by
  simp [Bset,inaccClasses]

lemma memM : v ∈ marks G c S X ↔ c v = X ∧ IsMovable G c S v := by
  simp [marks, colorClass]

lemma mark_iff (ha : X ∈ accClasses G c S) (hx : c x = X) :
    x ∈ marks G c S X ↔ ∃ i ∈ (accClasses G c S).erase X, Misses G (colorClass c i) x := by
  rw [memM, IsMovable, hx]
  constructor
  · rintro ⟨_,_,i,hi,ne,h⟩
    exact ⟨i,Finset.mem_erase.mpr ⟨ne,hi⟩,h⟩
  rintro ⟨i,hi,h⟩
  exact ⟨rfl,ha,i,(Finset.mem_erase.mp hi).2,(Finset.mem_erase.mp hi).1,h⟩

lemma budget (ha : X ∈ accClasses G c S) (v : V) :
    (degIn G (Bset G c S) v : ℤ) + degIn G (colorClass c X) v ≤
      (inaccCount G c S : ℤ) + 1 + epsInt G r v + missedOtherAcc G c S X v := by
  let O := (accClasses G c S).erase X
  let F := O.filter (fun i => Misses G (colorClass c i) v)
  let U := Bset G c S ∪ colorClass c X
  let N := G.neighborFinset v
  have sub : O \ F ⊆ (N \ N_in G U v).image c := by
    intro i hi
    obtain ⟨ho,hf⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨ne,hi⟩ := Finset.mem_erase.mp ho
    have hm : Meets G (colorClass c i) v := by
      by_contra hn
      exact hf (Finset.mem_filter.mpr ⟨ho,(not_meets_iff_misses ..).mp hn⟩)
    obtain ⟨p,hp,e⟩ := hm
    have eq := memC.mp hp
    refine Finset.mem_image.mpr ⟨p,Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e,?_⟩,eq⟩
    intro h
    rcases Finset.mem_union.mp (mem_N_in.mp h).2 with h | h
    · exact memB.mp h (eq.symm ▸ hi)
    exact ne (eq.symm.trans (memC.mp h))
  have h1 := (Finset.card_le_card sub).trans Finset.card_image_le
  have h2 : (N \ N_in G U v).card + degIn G U v = G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have du : degIn G U v = degIn G (Bset G c S) v + degIn G (colorClass c X) v :=
    degIn_union_disjoint G (CleanState.disj_X0_B0 ha).symm v
  have h3 : (O \ F).card + missedOtherAcc G c S X v = O.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have h4 : O.card + 1 = accCount G c S := Finset.card_erase_add_one ha
  have := accCount_add_inaccCount G c S
  unfold epsInt
  omega

lemma payer_bound (ha : X ∈ accClasses G c S) (hv : v ∈ Bset G c S) :
    (degIn G (Bset G c S) v : ℤ) + degIn G (colorClass c X) v ≤
      (inaccCount G c S : ℤ) + 1 + epsInt G r v := by
  have h0 : missedOtherAcc G c S X v = 0 := by
    unfold missedOtherAcc
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hi
    exact (not_meets_iff_misses ..).mpr hm (Bset_meets_acc hv (Finset.mem_erase.mp hi).2)
  have := budget ha v
  omega

lemma center_bound (ha : X ∈ accClasses G c S) (hx : x ∈ colorClass c X)
    (hn : x ∉ marks G c S X) :
    (degIn G (Bset G c S) x : ℤ) ≤ (inaccCount G c S : ℤ) + 1 + epsInt G r x := by
  have h0 : missedOtherAcc G c S X x = 0 := by
    unfold missedOtherAcc
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact hn ((mark_iff ha (memC.mp hx)).mpr
      ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩)
  have := budget ha x
  omega

/-- The routes avoiding X transfer verbatim. The outgoing witness at X
is retained whenever the target is full. -/
lemma exchange_access (h : HasMaxAccess G r s c S I) (t : IsTargetClass G c S X)
    (hg : IsNearColoring G r s g S Y) (e : IsCleanExchange G S X c g) :
    accClasses G g S = accClasses G c S ∧ HasMaxAccess G r s g S Y ∧
    IsTargetClass G g S X := by
  have route : ∀ i ∈ (accClasses G c S).erase X,
      ReachesIn G g ((accClasses G c S).erase X) i S :=
    fun _ hi => transfer (t.reaches_avoid hi) e.1
  have sub : accClasses G c S ⊆ accClasses G g S := by
    intro i hi
    rw [mem_accClasses_iff]
    by_cases ne : i ≠ X
    · exact reachesIn_mono (Finset.subset_univ _) (route _ (Finset.mem_erase.mpr ⟨ne,hi⟩))
    have eq := not_not.mp ne
    subst i
    by_cases xs : X = S
    · subst X; exact reachesIn_refl (Finset.mem_univ _)
    obtain ⟨m,hm,mv⟩ := exists_movable_of_acc_ne hi xs
    obtain ⟨j,hj,hmiss⟩ := (mark_iff hi (memC.mp hm)).mp (Finset.mem_filter.mpr ⟨hm,mv⟩)
    exact into (Finset.mem_univ _)
      ⟨m,Ne.symm (Finset.mem_erase.mp hj).1,memC.mp (e.2.1 m hm mv),by rw [e.1 _ hj]; exact hmiss⟩
      (reachesIn_mono (Finset.subset_univ _) (route j hj))
  have eq := (Finset.eq_of_subset_of_card_le sub (h.2 g S Y hg)).symm
  have cnt : accCount G g S = accCount G c S := by unfold accCount; rw [eq]
  refine ⟨eq,⟨hg,fun a i j hh => by rw [cnt]; exact h.2 a i j hh⟩,?_⟩
  rcases t with ⟨ha,hx⟩ | ⟨ha,ht⟩
  · exact Or.inl ⟨cnt.trans ha,hx⟩
  refine Or.inr ⟨by omega,by rw [eq]; exact ht.1,ht.2.1,?_⟩
  rw [eq]
  exact fun i hi ne => route i (Finset.mem_erase.mpr ⟨ne,hi⟩)

lemma exchange_marks (ha : X ∈ accClasses G c S) (e : IsCleanExchange G S X c g)
    (eq : accClasses G g S = accClasses G c S) :
    marks G g S X = marks G c S X := by
  have hg : X ∈ accClasses G g S := by rw [eq]; exact ha
  ext v
  constructor
  · intro hv
    have gv := (memM.mp hv).1
    obtain ⟨j,hj,miss⟩ := (mark_iff hg gv).mp hv
    rw [eq] at hj
    rw [e.1 _ hj] at miss
    have cv : v ∈ colorClass c X := by
      by_contra hn
      have vb := (e.2.2 v (Finset.mem_sdiff.mpr ⟨memC.mpr gv,hn⟩)).1
      exact (not_meets_iff_misses ..).mpr miss (Bset_meets_acc vb (Finset.mem_erase.mp hj).2)
    exact (mark_iff ha (memC.mp cv)).mpr ⟨j,hj,miss⟩
  · intro hv
    obtain ⟨hx,mv⟩ := Finset.mem_filter.mp hv
    obtain ⟨j,hj,miss⟩ := (mark_iff ha (memC.mp hx)).mp hv
    refine (mark_iff hg (memC.mp (e.2.1 v hx mv))).mpr ⟨j,by rw [eq]; exact hj,?_⟩
    rw [e.1 _ hj]; exact miss

lemma fixed_side (eq : accClasses G g S = accClasses G c S)
    (fix : ∀ i ∈ (accClasses G c S).erase X, colorClass g i = colorClass c i)
    (ng : g v ≠ X) (nc : c v ≠ X) : v ∈ Bset G g S ↔ v ∈ Bset G c S := by
  rw [memB,memB,eq]
  apply not_congr
  constructor
  · intro h
    have h' := fix _ (Finset.mem_erase.mpr ⟨ng,h⟩)
    have he : c v = g v := memC.mp (by rw [← h']; exact memC.mpr rfl)
    rwa [he]
  · intro h
    have h' := fix _ (Finset.mem_erase.mpr ⟨nc,h⟩)
    have he : g v = c v := memC.mp (by rw [h']; exact memC.mpr rfl)
    rwa [he]

lemma retained_degree (hc : IsProper G c) (hg : IsProper G g)
    (eq : accClasses G g S = accClasses G c S)
    (fix : ∀ i ∈ (accClasses G c S).erase X, colorClass g i = colorClass c i)
    (cx : c x = X) (gx : g x = X) : degIn G (Bset G g S) x = degIn G (Bset G c S) x := by
  unfold degIn
  congr 1
  ext v
  rw [mem_N_in,mem_N_in]
  exact and_congr_right fun e => fixed_side eq fix
    (fun h => hg _ _ e (gx.trans h.symm)) (fun h => hc _ _ e (cx.trans h.symm))

lemma exchange_phi {F : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c S) F)
    (hc : IsProper G c) (hg : IsProper G g) (ha : X ∈ accClasses G c S)
    (eq : accClasses G g S = accClasses G c S) (e : IsCleanExchange G S X c g) :
    Phi G F g S X ≤ Phi G F c S X := by
  let U := colorClass g X ∩ colorClass c X
  have sub : U ⊆ colorClass g X := @fun _ h => (Finset.mem_inter.mp h).1
  have sub' : U ⊆ colorClass c X := @fun _ h => (Finset.mem_inter.mp h).2
  unfold Phi
  rw [← Finset.sum_sdiff sub]
  have zero : ∑ p ∈ colorClass g X \ U, F p (degIn G (Bset G g S) p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨pg,pn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pb,nl,_⟩ := e.2.2 p (Finset.mem_sdiff.mpr ⟨pg,
      fun h => pn (Finset.mem_inter.mpr ⟨pg,h⟩)⟩)
    have dg : degIn G (Bset G g S) p ≤ degIn G (Bset G c S ∪ colorClass c X) p := by
      apply subdeg
      intro v hv
      by_cases cv : c v = X
      · exact Finset.mem_union_right _ (memC.mpr cv)
      have ng : g v ≠ X := fun h => memB.mp hv (by rw [h,eq]; exact ha)
      exact Finset.mem_union_left _ ((fixed_side eq e.1 ng cv).mp hv)
    rw [degIn_union_disjoint G (CleanState.disj_X0_B0 ha).symm] at dg
    have := payer_bound ha pb
    apply hf.2.2
    unfold IsLarge at nl
    unfold epsInt at *
    omega
  rw [zero, zero_add]
  have same : ∑ p ∈ U, F p (degIn G (Bset G g S) p) =
      ∑ p ∈ U, F p (degIn G (Bset G c S) p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨pg,pc⟩ := Finset.mem_inter.mp hp
    rw [retained_degree hc hg eq e.1 (memC.mp pc) (memC.mp pg)]
  rw [same]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub' (fun p _ _ => hf.1 p _)

structure Selected (G : SimpleGraph V) [DecidableRel G.Adj] (s b : ℕ)
    (c : V → Fin r) (S I X : Fin r) (q_opt : Option V) : Prop where
  minimal : IsMinCounterexample r s G
  maximum : HasMaxAccess G r s c S I
  target : IsTargetClass G c S X
  count : inaccCount G c S = b
  two : 2 ≤ b
  clean : CleanOn G (Bset G c S) b
  original : ∀ p ∈ Bset G c S, (∀ q₁, q_opt = some q₁ → p ≠ q₁) →
    ∀ z ∈ colorClass c X, N_in G (colorClass c X) p = {z} → ¬ IsLarge G r z
  keep : ∀ a j, IsNearColoring G r s a S j → IsCleanExchange G S X c a →
    (∀ q₁, q_opt = some q₁ → q₁ ∉ colorClass a X \ colorClass c X) →
    ∀ z ∈ colorClass c X, IsLarge G r z → a z = X

variable {q_opt : Option V}

lemma selected_of_min_avoid (m : IsMinCounterexample r s G)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (fam : CleanFamilyAvoid G r s S X v_f_opt P)
    (hP : P c I) (hb : 2 ≤ inaccCount G c S)
    {F : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c S) F)
    (minPhi : ∀ a j, P a j → Phi G F c S X ≤ Phi G F a S X)
    (maxLg : ∀ a j, P a j → Phi G F a S X = Phi G F c S X →
      largePayerCount G r a S ≤ largePayerCount G r c S)
    (hc : IsClean G c S)
    (noLg : ∀ p ∈ Bset G c S, (∀ v_f, v_f_opt = some v_f → ¬ G.Adj p v_f) →
      ∀ z ∈ colorClass c X, N_in G (colorClass c X) p = {z} → ¬ IsLarge G r z)
    (hq_rel : ∀ v_f, v_f_opt = some v_f → ∀ p ∈ Bset G c S, G.Adj p v_f → ∃ q₁, q_opt = some q₁ ∧ p = q₁) :
    Selected G s (inaccCount G c S) c S I X q_opt := by
  obtain ⟨mx,t⟩ := fam.valid _ _ hP
  refine ⟨m,mx,t,rfl,hb,hc,fun p hp hne => noLg p hp (fun v_f hvf hadj => ?_),?_⟩
  · rcases hq_rel v_f hvf p hp hadj with ⟨q₁, hq, rfl⟩
    exact hne p hq rfl
  intro a j hn e hq_avoid z hz lg
  have eq := (exchange_access mx t hn e).1
  have e_av : IsCleanExchangeAvoid G S X v_f_opt c a := by
    refine ⟨e, fun v_f hvf u hu hadj => ?_⟩
    rcases hq_rel v_f hvf u (e.2.2 u hu).1 hadj with ⟨q₁, hq, rfl⟩
    exact hq_avoid u hq hu
  have hP' := fam.closed c I a j hP hn e_av
  have ph := exchange_phi hf mx.1.2.1 hn.2.1 t.mem_acc eq e
  have le := maxLg a j hP' (le_antisymm ph (minPhi _ _ hP'))
  have sub : (Bset G c S).filter (IsLarge G r) ⊆ (Bset G a S).filter (IsLarge G r) := by
    intro p hp
    obtain ⟨pb,pl⟩ := Finset.mem_filter.mp hp
    have nc : c p ≠ X := fun h => memB.mp pb (by rw [h]; exact t.mem_acc)
    have ng : a p ≠ X := fun h => (e.2.2 p (Finset.mem_sdiff.mpr ⟨memC.mpr h,
      fun hx => nc (memC.mp hx)⟩)).2.1 pl
    exact Finset.mem_filter.mpr ⟨(fixed_side eq e.1 ng nc).mpr pb,pl⟩
  by_contra nz
  have zb : z ∈ Bset G a S := by
    rw [memB,eq]
    intro ha
    have az : z ∈ colorClass c (a z) := by
      rw [← e.1 _ (Finset.mem_erase.mpr ⟨nz,ha⟩)]; exact memC.mpr rfl
    exact nz ((memC.mp az).symm.trans (memC.mp hz))
  have h : z ∈ (Bset G a S).filter (IsLarge G r) := Finset.mem_filter.mpr ⟨zb,lg⟩
  rw [← Finset.eq_of_subset_of_card_le sub le] at h
  exact Finset.disjoint_left.mp (CleanState.disj_X0_B0 t.mem_acc) hz (Finset.mem_filter.mp h).1

lemma selected_of_min (m : IsMinCounterexample r s G)
    {P : (V → Fin r) → Fin r → Prop} (fam : CleanFamily G r s S X P)
    (hP : P c I) (hb : 2 ≤ inaccCount G c S)
    {F : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c S) F)
    (minPhi : ∀ a j, P a j → Phi G F c S X ≤ Phi G F a S X)
    (maxLg : ∀ a j, P a j → Phi G F a S X = Phi G F c S X →
      largePayerCount G r a S ≤ largePayerCount G r c S)
    (hc : IsClean G c S)
    (noLg : ∀ p ∈ Bset G c S, ∀ z ∈ colorClass c X,
      N_in G (colorClass c X) p = {z} → ¬ IsLarge G r z) :
    Selected G s (inaccCount G c S) c S I X none :=
  selected_of_min_avoid m fam.toAvoid hP hb hf minPhi maxLg hc
    (fun p hp _ => noLg p hp) (fun _ h => by simp at h)

lemma Selected.bound (k : Selected G s b c S I X q_opt) (hx : x ∈ colorClass c X)
    (nm : x ∉ marks G c S X) : degIn G (Bset G c S) x ≤ 2*b := by
  have hd := center_bound k.target.mem_acc hx nm
  rw [k.count] at hd
  by_contra h
  have lg : IsLarge G r x := by
    have := k.two
    unfold epsInt at hd; unfold IsLarge; omega
  have hex_p : ∃ p ∈ N_in G (Bset G c S) x, ∀ q₁, q_opt = some q₁ → p ≠ q₁ := by
    cases hq : q_opt with
    | none =>
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < degIn G (Bset G c S) x by omega)
      exact ⟨p, hp, fun _ h' => by simp at h'⟩
    | some q₁ =>
      have hcard_er : 0 < ((N_in G (Bset G c S) x).erase q₁).card := by
        have := Finset.card_erase_le (s := N_in G (Bset G c S) x) (a := q₁)
        by_cases hmem : q₁ ∈ N_in G (Bset G c S) x
        · have h1 := Finset.card_erase_add_one hmem
          have := k.two; unfold degIn at h; omega
        · rw [Finset.erase_eq_of_notMem hmem]; unfold degIn at h; omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_er
      exact ⟨p, (Finset.mem_erase.mp hp).2, fun q' h' => by cases h'; exact (Finset.mem_erase.mp hp).1⟩
  obtain ⟨p, hp, hp_ne⟩ := hex_p
  obtain ⟨e,pb⟩ := mem_N_in.mp hp
  have hp' := payer_bound k.target.mem_acc pb
  rw [k.count] at hp'
  have := epsInt_add_le_zero k.minimal.hadm.1 e
  exact k.original p pb hp_ne x hx (solo_of_le hx e.symm (by omega)) lg

variable {H J : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel J.Adj]
  {C D T R E U A B : Finset V} {l : List (CliqueStep V)}

structure Prefix (G : SimpleGraph V) [DecidableRel G.Adj] (s b : ℕ) (c : V → Fin r)
    (S X : Fin r) (l : List (CliqueStep V)) (q : ℕ) (C D : Finset V)
    (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V) : Prop where
  trace : Trace G r b (marks G c S X) (colorClass c X) (Bset G c S) l C D H R
  lift : Lifts G H (colorClass c X) (Bset G c S) C D (marks G c S X) R s q b (palette G c S X)
  centers : C ⊆ colorClass c X
  payers : D ⊆ Bset G c S
  kept : marks G c S X ⊆ C
  high : ∀ z ∈ colorClass c X, b+2 ≤ degIn G (Bset G c S) z → z ∈ C
  degree : ∀ z ∈ C, degIn G D z = degIn G (Bset G c S) z
  removed : ∀ p ∈ Bset G c S, p ∉ D → ¬ IsLarge G r p
  cardD : D.card = b*q+1
  cardC : C.card + s = (colorClass c X).card + q
  length : l.length + q = s
  old : G ≤ H
  same : ∀ z ∈ C, ∀ p, H.Adj z p ↔ G.Adj z p
  sign : ∀ p ∈ D, ∀ z ∈ D, H.Adj p z → epsInt G r p + epsInt G r z ≤ 0
  localBound : ∀ p ∈ D, (degIn H D p : ℤ) + degIn G C p ≤ (b : ℤ) + 1 + epsInt G r p
  internal : ∀ p ∈ D, (degIn H D p : ℤ) ≤ (b : ℤ) + epsInt G r p
  proper : ∃ f : V → Fin b, ProperOn H D f
  clean : CleanOn H D b
  recorded : R ⊆ D
  sparse : ∀ p ∈ R, degIn H D p ≤ 1 ∧ 0 ≤ epsInt G r p

lemma Selected.br (k : Selected G s b c S I X q_opt) : b < r := by
  have := k.count
  have := accCount_add_inaccCount G c S
  have := accCount_pos G c S
  omega

lemma Selected.pal (k : Selected G s b c S I X q_opt) : (palette G c S X).card = b+1 := by
  have ne : X ∉ inaccClasses G c S := fun h => (Finset.mem_sdiff.mp h).2 k.target.mem_acc
  rw [palette, Finset.card_insert_of_notMem ne]
  exact congrArg (fun n => n+1) k.count

def Selected.names (k : Selected G s b c S I X q_opt) : Fin b ≃ inaccClasses G c S :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact k.count)).symm

lemma Selected.initial (k : Selected G s b c S I X q_opt) :
    Prefix G s b c S X [] s (colorClass c X) (Bset G c S) G ∅ := by
  have bd := fun p (hp : p ∈ Bset G c S) => payer_bound k.target.mem_acc hp
  rw [k.count] at bd
  refine ⟨.start,?_,Finset.Subset.refl _,Finset.Subset.refl _,Finset.filter_subset _ _,
    fun _ h _ => h, fun _ _ => rfl,fun _ h hn => (hn h).elim,?_,rfl,by simp,le_rfl,
    fun _ _ _ => Iff.rfl,fun _ _ _ _ e => epsInt_add_le_zero k.minimal.hadm.1 e,
    bd,?_,?_,k.clean,Finset.empty_subset _,fun p hp => (Finset.notMem_empty p hp).elim⟩
  · intro E _ a g ha hg _
    exact ⟨a,g,ha,hg,fun _ _ => ⟨rfl,rfl⟩,fun _ h hn => (hn h).elim,fun _ _ => rfl⟩
  · rw [← k.count]; exact (card_Aset_and_Bset k.maximum.1 k.minimal.hfail).2
  · intro p hp
    have := bd p hp
    have := (meets_iff_degIn_pos ..).mp (Bset_meets_acc hp k.target.mem_acc)
    omega
  · let f : V → Fin b := fun p => if h : c p ∈ inaccClasses G c S then k.names.symm ⟨c p,h⟩
        else ⟨0,by have := k.two; omega⟩
    refine ⟨f,fun p hp z hz e eq => ?_⟩
    have h1 : c p ∈ inaccClasses G c S := (Finset.mem_filter.mp hp).2
    have h2 : c z ∈ inaccClasses G c S := (Finset.mem_filter.mp hz).2
    simp only [f,h1,h2,↓reduceDIte] at eq
    exact k.maximum.1.2.1 _ _ e (congrArg Subtype.val (k.names.symm.injective eq))

lemma Prefix.disj (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt) :
    Disjoint C D := Disjoint.mono p.centers p.payers (CleanState.disj_X0_B0 k.target.mem_acc)

lemma Prefix.indep (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hu : u ∈ C) (hv : v ∈ C) : ¬ H.Adj u v := fun e =>
  k.maximum.1.2.1 _ _ ((p.same _ hu _).mp e)
    ((memC.mp (p.centers hu)).trans (memC.mp (p.centers hv)).symm)

lemma Prefix.ore (p : Prefix G s b c S X l q C D H R) : OreOn H D b :=
  ore_of_bound p.internal p.sign

lemma Prefix.delete (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hv : v ∈ D) : ∃ f : V → Fin b, ExactOn H (D.erase v) q f := by
  obtain ⟨f,hf⟩ := p.proper
  have h := balance_delete_from_clean k.minimal (H.induce (D : Set V)) k.two k.br
    (q := q) (by simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact p.cardD) p.ore.induced
    hf.colorable p.clean ⟨v,hv⟩
  let e : H.induce (D.erase v : Set V) ≃g
      (H.induce (D : Set V)).induce {a : (D : Set V) | a ≠ ⟨v,hv⟩} :=
    { toFun := fun a => ⟨⟨a.1,(Finset.mem_erase.mp a.2).2⟩,
        fun he => (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val he)⟩
      invFun := fun a => ⟨a.1.1,Finset.mem_erase.mpr ⟨fun he => a.2 (Subtype.ext he),a.1.2⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  exact exact_of_balance (by have := k.two; omega)
    (by have := p.cardD; have := Finset.card_erase_add_one hv; omega) (iso_balance e h)

def Independent (H : SimpleGraph V) (A : Finset V) := ∀ a ∈ A, ∀ z ∈ A, ¬ H.Adj a z

omit [Fintype V] [DecidableRel H.Adj] in
lemma Independent.insert (h : Independent H A) (hm : ∀ z ∈ A, ¬ H.Adj v z) :
    Independent H (insert v A) := by
  intro i hi j hj e
  rcases Finset.mem_insert.mp hi with rfl | hi'
  · rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact e.ne rfl
    · exact hm _ hj' e
  · rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hm _ hi' e.symm
    · exact h _ hi' _ hj' e

omit [DecidableRel G.Adj] in
/-- Splice a proper local coloring into the old coloring. The old
preimage of L may already exclude an exported mark. -/
lemma splice {L : Finset (Fin r)} (hc : IsProper G c)
    (dom : ∀ z, z ∈ U ↔ c z ∈ L) (hg : ProperOn G U g) (mem : ∀ z ∈ U, g z ∈ L) :
    IsProper G (patch U g c) ∧
    (∀ i, i ∉ L → colorClass (patch U g c) i = colorClass c i) ∧
    ∀ i ∈ L, colorClass (patch U g c) i = U.filter (fun z => g z = i) := by
  refine ⟨?_,?_,?_⟩
  · intro a z e
    by_cases ha : a ∈ U <;> by_cases hz : z ∈ U
    · rw [patch_in ha,patch_in hz]; exact hg _ ha _ hz e
    · rw [patch_in ha,patch_out hz]
      exact fun h => hz ((dom z).mpr (h ▸ mem a ha))
    · rw [patch_out ha,patch_in hz]
      exact fun h => ha ((dom a).mpr (h.symm ▸ mem z hz))
    rw [patch_out ha,patch_out hz]; exact hc _ _ e
  · intro i hi
    ext a
    rw [memC,memC]
    by_cases ha : a ∈ U
    · rw [patch_in ha]
      exact iff_of_false (fun h => hi (h ▸ mem a ha)) (fun h => hi (h ▸ (dom a).mp ha))
    rw [patch_out ha]
  · intro i hi
    ext a
    rw [memC,Finset.mem_filter]
    by_cases ha : a ∈ U
    · rw [patch_in ha]; simp [ha]
    rw [patch_out ha]
    exact iff_of_false (fun h => ha ((dom a).mpr (h.symm ▸ hi))) (fun h => ha h.1)

structure Division (H : SimpleGraph V) (Z A U : Finset V) : Prop where
  split : Z = A ∪ U
  disj : Disjoint A U
  indep : Independent H A

/-- A specified move can be imposed on a boundary by using a second
proper coloring, with just one different value. -/
def Preserve (H : SimpleGraph V) (D R Z A : Finset V) (b : ℕ) (W : Finset V) :=
  W = ∅ ∨ (3 ≤ b ∧ ∃ w ∈ D \ R, W = {w} ∧ w ∈ Z ∧ w ∉ A ∧ ∀ i ∈ A, ¬ H.Adj w i)

variable {W : Finset V}

omit [Fintype V] [DecidableRel H.Adj] in
lemma second {Z : Finset V} (h : Preserve H D R Z A b W) (hp : ProperOn H Z g)
    (eq : ∀ z ∈ Z, g z = X ↔ z ∈ A) :
    ∃ a : V → Fin r, ProperOn H Z a ∧
      (g = a ∨ (3 ≤ b ∧ ∃ w ∈ D \ R, ∀ i, i ≠ w → g i = a i)) ∧
      ∀ w ∈ W, w ∈ Z ∧ a w = X ∧ ∀ i, i ≠ w → g i = a i := by
  rcases h with h | ⟨hb,w,hw,rfl,hz,_,miss⟩
  · subst W; exact ⟨g,hp,Or.inl rfl,fun _ h' => (Finset.notMem_empty _ h').elim⟩
  let a := patch {w} (fun _ => X) g
  have diff : ∀ i, i ≠ w → g i = a i := fun _ hi =>
    (patch_out (fun he => hi (Finset.mem_singleton.mp he))).symm
  have aw : a w = X := patch_in (Finset.mem_singleton_self _)
  refine ⟨a,?_,Or.inr ⟨hb,w,hw,diff⟩,?_⟩
  · intro i hi j hj e
    by_cases iw : i = w
    · subst i; rw [aw,← diff j e.symm.ne]
      exact fun h' => miss j ((eq _ hj).mp h'.symm) e
    rw [← diff i iw]
    by_cases jw : j = w
    · subst j; rw [aw]; exact fun h' => miss i ((eq _ hi).mp h') e.symm
    rw [← diff j jw]; exact hp _ hi _ hj e
  · intro i hi
    rw [Finset.mem_singleton.mp hi]; exact ⟨hz,aw,diff⟩

structure Completion (G : SimpleGraph V) [DecidableRel G.Adj] (c base : V → Fin r) (S X : Fin r)
    (Z A W : Finset V) (q s : ℕ) (a : V → Fin r) : Prop where
  proper : IsProper G a
  fixed : ∀ i, i ∉ palette G c S X → colorClass a i = colorClass base i
  target : ∀ i ∈ Z, a i = X ↔ i ∈ A
  size : (colorClass a X).card + q = A.card + s
  misses : ∀ p ∈ W, Misses G (colorClass a X) p

lemma Prefix.complete (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    {base : V → Fin r} (hp : IsProper G base) (he : E ⊆ marks G c S X)
    (dom : ∀ z, z ∈ zone (colorClass c X) (Bset G c S) E ↔ base z ∈ palette G c S X)
    (part : Division H (zone C D E) A U) {f : V → Fin b} (hf : ProperOn H U f)
    (keep : Preserve H D R (zone C D E) A b W) :
    ∃ a : V → Fin r, Completion G c base S X (zone C D E) A W q s a ∧
      ∀ i, (colorClass a (k.names i).1).card + q = tally U f i + s := by
  let Z := zone C D E
  let Z₀ := zone (colorClass c X) (Bset G c S) E
  have partition : Z = A ∪ U := part.split
  let g : V → Fin r := fun z => if z ∈ A then X else (k.names (f z)).1
  have ne : ∀ i, (k.names i).1 ≠ X := fun i h =>
    (Finset.mem_sdiff.mp (k.names i).2).2 (h.symm ▸ k.target.mem_acc)
  have ga : ∀ z, g z = X ↔ z ∈ A := by
    intro z
    by_cases h : z ∈ A
    · simp [g,h]
    simp [g,h,ne]
  have gu : ∀ z ∈ U, g z = (k.names (f z)).1 := fun z hz => by
    have h : z ∉ A := fun ha => Finset.disjoint_left.mp part.disj ha hz
    simp [g,h]
  have pg : ProperOn H Z g := by
    intro i hi j hj e eq
    by_cases h : i ∈ A
    · exact part.indep _ h _ ((ga _).mp (eq.symm.trans ((ga _).mpr h))) e
    have hj' : j ∉ A := fun h' => h ((ga _).mp (eq.trans ((ga _).mpr h')))
    have ui := (Finset.mem_union.mp (partition ▸ hi)).resolve_left h
    have uj := (Finset.mem_union.mp (partition ▸ hj)).resolve_left hj'
    rw [gu _ ui,gu _ uj] at eq
    exact hf _ ui _ uj e (k.names.injective (Subtype.ext eq))
  obtain ⟨g',pg',diff,move⟩ := second keep pg (fun z _ => ga z)
  obtain ⟨a,h,pa,ph,ag,new,sz⟩ := p.lift E he g g' pg pg' diff
  have sub : Z ⊆ Z₀ := by
    intro i hi
    rcases Finset.mem_union.mp hi with h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨p.centers (Finset.mem_sdiff.mp h').1,(Finset.mem_sdiff.mp h').2⟩)
    exact Finset.mem_union_right _ (p.payers h')
  have mem : ∀ z ∈ Z₀, a z ∈ palette G c S X := by
    intro z hz
    by_cases hh : z ∈ Z
    · rw [(ag _ hh).1]
      by_cases ha : z ∈ A
      · rw [(ga _).mpr ha]; exact Finset.mem_insert_self _ _
      rw [gu _ ((Finset.mem_union.mp (partition ▸ hh)).resolve_left ha)]
      exact Finset.mem_insert.mpr (Or.inr (k.names _).2)
    exact (new _ hz hh).1
  obtain ⟨prop,fix,cl⟩ := splice hp dom pa mem
  have xl : X ∈ palette G c S X := Finset.mem_insert_self _ _
  refine ⟨patch Z₀ a base,⟨prop,fix,?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [patch_in (sub hi),(ag _ hi).1]; exact ga i
  · rw [cl _ xl]
    have eq : Z.filter (fun z => g z = X) = A := by
      ext z
      rw [Finset.mem_filter,ga]
      exact ⟨And.right,fun ha => ⟨by rw [partition]; exact Finset.mem_union_left _ ha,ha⟩⟩
    have hsz := sz _ xl
    rw [show tally Z g X = A.card by unfold tally; rw [eq]] at hsz
    exact hsz
  · intro w hw z hz e
    rw [cl _ xl] at hz
    obtain ⟨hz,az⟩ := Finset.mem_filter.mp hz
    obtain ⟨wz,gw,oth⟩ := move _ hw
    apply ph _ (sub wz) _ hz e
    rw [(ag _ wz).2,gw,← az]
    by_cases zh : z ∈ Z
    · rw [(ag _ zh).1,(ag _ zh).2,oth _ e.symm.ne]
    exact (new _ hz zh).2
  · intro i
    have il : (k.names i).1 ∈ palette G c S X := Finset.mem_insert.mpr (Or.inr (k.names i).2)
    have eq : Z.filter (fun z => g z = (k.names i).1) = U.filter (fun z => f z = i) := by
      ext z
      rw [Finset.mem_filter,Finset.mem_filter]
      constructor
      · rintro ⟨hz,ez⟩
        have na : z ∉ A := fun h' => ne i (ez.symm.trans ((ga _).mpr h'))
        have zu := (Finset.mem_union.mp (partition ▸ hz)).resolve_left na
        exact ⟨zu,k.names.injective (Subtype.ext ((gu _ zu).symm.trans ez))⟩
      rintro ⟨zu,ez⟩
      exact ⟨by rw [partition]; exact Finset.mem_union_right _ zu,
        by rw [gu _ zu,ez]⟩
    rw [cl _ il]
    have hsz := sz _ il
    rw [show tally Z g (k.names i).1 = tally U f i by unfold tally; rw [eq]] at hsz
    exact hsz

lemma Selected.outside (_k : Selected G s b c S I X q_opt) (i : Fin r) :
    i ∉ palette G c S X ↔ i ∈ (accClasses G c S).erase X := by
  simp [palette,inaccClasses]

lemma Selected.domain (_k : Selected G s b c S I X q_opt) (z : V) :
    z ∈ zone (colorClass c X) (Bset G c S) ∅ ↔ c z ∈ palette G c S X := by
  simp [zone,palette,Bset,colorClass]

lemma Selected.export (k : Selected G s b c S I X q_opt)
    (he : (S = X ∧ E = ∅) ∨ ∃ m ∈ marks G c S X, E = {m}) :
    ∃ a : V → Fin r, IsNearColoring G r s a X I ∧
      (∀ z, z ∈ zone (colorClass c X) (Bset G c S) E ↔ a z ∈ palette G c S X) := by
  rcases he with ⟨rfl,rfl⟩ | ⟨m,hm,rfl⟩
  · exact ⟨c,k.maximum.1,k.domain⟩
  have ht : IsTerminal G c S X := by
    rcases k.target with ⟨cnt,hx⟩ | h
    · obtain ⟨j,hj,_⟩ := (mark_iff k.target.mem_acc (memM.mp hm).1).mp hm
      have hl := Finset.card_erase_add_one k.target.mem_acc
      have := Finset.card_pos.mpr ⟨j,hj⟩
      unfold accCount at cnt
      omega
    exact h.2
  obtain ⟨a,ha,ax,ab,_⟩ := export_movable k.maximum.1 k.minimal.hfail ht
    (memM.mp hm).1 (memM.mp hm).2
  refine ⟨a,ha,fun z => ?_⟩
  have hiff : a z ∈ inaccClasses G c S ↔ c z ∈ inaccClasses G c S := by
    constructor
    · intro h
      have eq : c z = a z := memC.mp (by rw [← ab _ h]; exact memC.mpr rfl)
      rwa [eq]
    intro h
    have eq : a z = c z := memC.mp (by rw [ab _ h]; exact memC.mpr rfl)
    rwa [eq]
  simp only [zone,Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Bset,Finset.mem_filter,
    Finset.mem_univ,true_and,palette,Finset.mem_insert,hiff]
  rw [← memC (c := a) (X := X) (v := z),ax,Finset.mem_erase]
  rw [and_comm]

def Export (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) (S X : Fin r)
    (E : Finset V) :=
  (S = X ∧ E = ∅) ∨ ∃ m ∈ marks G c S X, E = {m}

lemma Selected.some_export (k : Selected G s b c S I X q_opt) : ∃ E, Export G c S X E := by
  by_cases h : X = S
  · exact ⟨∅,Or.inl ⟨h.symm,rfl⟩⟩
  obtain ⟨m,hm,mv⟩ := exists_movable_of_acc_ne k.target.mem_acc h
  exact ⟨{m},Or.inr ⟨m,Finset.mem_filter.mpr ⟨hm,mv⟩,rfl⟩⟩

lemma Export.sub (e : Export G c S X E) : E ⊆ marks G c S X := by
  rcases e with ⟨_,rfl⟩ | ⟨m,hm,rfl⟩
  · exact Finset.empty_subset _
  exact Finset.singleton_subset_iff.mpr hm

lemma Prefix.export_size (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (e : Export G c S X E) : (C \ E).card + 1 = q := by
  have sz := p.cardC
  have eq := Finset.card_sdiff_add_card_eq_card (e.sub.trans p.kept)
  have il := (Finset.mem_sdiff.mp (surplus_mem_inaccClasses k.maximum.1 k.minimal.hfail)).2
  have xi : X ≠ I := fun h => il (h ▸ k.target.mem_acc)
  rcases e with ⟨rfl,rfl⟩ | ⟨m,hm,rfl⟩
  · rw [Finset.card_empty] at eq
    have := k.maximum.1.2.2.1
    omega
  rw [Finset.card_singleton] at eq
  rcases k.target with ⟨cnt,_⟩ | ht
  · obtain ⟨j,hj,_⟩ := (mark_iff k.target.mem_acc (memM.mp hm).1).mp hm
    have := Finset.card_erase_add_one k.target.mem_acc
    have := Finset.card_pos.mpr ⟨j,hj⟩
    unfold accCount at cnt
    omega
  have := k.maximum.1.2.2.2.2 _ ht.2.2.1 xi
  omega

lemma Prefix.finish (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (e : Export G c S X E) (d : Division H (zone C D E) A U)
    (size : A.card = q) {f : V → Fin b} (hf : ExactOn H U q f) : False := by
  obtain ⟨base,hn,dom⟩ := k.export e
  obtain ⟨a,ha,sz⟩ := p.complete k hn.2.1 e.sub dom d hf.1 (W := ∅) (Or.inl rfl)
  apply k.minimal.hfail
  apply IsEqualColoring.equitablyColorableFin (s := s) (c := a)
  refine ⟨ha.proper,fun i => ?_⟩
  by_cases ix : i = X
  · subst i; have := ha.size; omega
  by_cases h : i ∈ inaccClasses G c S
  · obtain ⟨j,hj⟩ := k.names.surjective ⟨i,h⟩
    have hc := sz j
    rw [hj,hf.2] at hc
    change (colorClass a i).card + q = q + s at hc
    omega
  have hi := surplus_mem_inaccClasses k.maximum.1 k.minimal.hfail
  rw [ha.fixed _ (fun hl => h ((Finset.mem_insert.mp hl).resolve_left ix))]
  exact hn.2.2.2.2 i ix (fun he => h (he.symm ▸ hi))

/-- Moving just one payer into the vacancy. -/
lemma Prefix.one (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (e : Export G c S X E) (hv : v ∈ D) (miss : Misses G (C \ E) v) : False := by
  obtain ⟨f,hf⟩ := p.delete k hv
  have dis := p.disj k
  have nv : v ∉ C \ E := fun h => Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp h).1 hv
  have ind : Independent H (C \ E) := fun _ hi _ hj =>
    p.indep k (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1
  refine p.finish k e (A := insert v (C \ E)) ⟨?_,?_,ind.insert ?_⟩
    (by rw [Finset.card_insert_of_notMem nv,p.export_size k e]) hf
  · ext z
    by_cases h : z = v
    · subst z; simp [zone,hv]
    simp [zone,h]
  · rw [Finset.disjoint_left]
    intro z hz hu
    rcases Finset.mem_insert.mp hz with eq | hz
    · exact (Finset.mem_erase.mp hu).1 eq
    exact Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp hz).1 (Finset.mem_erase.mp hu).2
  · intro z hz ez
    exact miss _ hz ((p.same _ (Finset.mem_sdiff.mp hz).1 _).mp ez.symm).symm

lemma Prefix.contact (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hv : v ∈ D) : (N_in G C v).Nonempty := by
  by_contra hn
  obtain ⟨E,e⟩ := k.some_export
  exact p.one k e hv (fun z hz ez => hn ⟨z,mem_N_in.mpr ⟨ez,(Finset.mem_sdiff.mp hz).1⟩⟩)

lemma Prefix.unmarked (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hv : v ∈ D) (hs : N_in G C v = {x}) : x ∉ marks G c S X := by
  intro hm
  exact p.one k (E := {x}) (Or.inr ⟨x,hm,rfl⟩) hv fun _ hz e =>
    (Finset.mem_sdiff.mp hz).2 (Finset.mem_singleton.mpr (solo_only hs (Finset.mem_sdiff.mp hz).1 e))

def star (D : Finset V) (x v w : V) := insert x ((D.erase v).erase w)

lemma Prefix.solo_misses (p : Prefix G s b c S X l q C D H R)
    (hs : N_in G C v = {x}) : Misses H (C.erase x) v := by
  intro i hi e
  obtain ⟨ne,hc⟩ := Finset.mem_erase.mp hi
  exact ne (solo_only hs hc ((p.same _ hc _).mp e.symm).symm)

omit [Fintype V] in
lemma star_card (hd : D.card = b*q+1) (nx : x ∉ D) (hv : v ∈ D) (hw : w ∈ D) (ne : w ≠ v) :
    (star D x v w).card = b*q := by
  rw [star, Finset.card_insert_of_notMem (fun h => nx
    (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2),
    Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne,hw⟩)]
  have := Finset.card_erase_add_one hv
  omega

lemma Prefix.pair (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hx : x ∈ C) (hv : v ∈ D) (hw : w ∈ D) (ne : w ≠ v) (na : ¬ H.Adj w v)
    (sv : N_in G C v = {x}) (sw : N_in G C w = {x}) :
    ¬ EquitablyColorableFin (H.induce (star D x v w : Set V)) b := by
  intro hbal
  have dis := Finset.disjoint_left.mp (p.disj k)
  have nx := dis hx
  obtain ⟨f,hf⟩ := exact_of_balance (by have := k.two; omega)
    (star_card p.cardD nx hv hw ne) hbal
  obtain ⟨E,e⟩ := k.some_export
  have xe := Finset.mem_sdiff.mpr ⟨hx,fun h => p.unmarked k hv sv (e.sub h)⟩
  let A := (C \ E).erase x
  have sub : A ⊆ C.erase x := @fun _ hi => Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hi).1,(Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).1⟩
  have ac : A ⊆ C := sub.trans (Finset.erase_subset _ _)
  have ind : Independent H A := fun _ ha _ hz => p.indep k (ac ha) (ac hz)
  have ind' := ind.insert (v := v) (fun _ hi => p.solo_misses sv _ (sub hi))
  have nw : w ∉ insert v A := fun h =>
    (Finset.mem_insert.mp h).elim ne (fun h' => dis (ac h') hw)
  have nv : v ∉ A := fun h => dis (ac h) hv
  refine p.finish k e (A := insert w (insert v A)) ⟨?_,?_,ind'.insert ?_⟩ ?_ hf
  · ext i
    by_cases ix : i = x
    · subst i; exact iff_of_true (Finset.mem_union_left _ xe)
        (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    by_cases iv : i = v
    · subst i; simp [zone,hv]
    by_cases iw : i = w
    · subst i; simp [zone,hw]
    simp [zone,star,A,ix,iv,iw]
  · rw [Finset.disjoint_left]
    intro i hi hz
    rcases Finset.mem_insert.mp hz with eq | hz
    · subst i
      rcases Finset.mem_insert.mp hi with eq | hi
      · exact nx (eq.symm ▸ hw)
      rcases Finset.mem_insert.mp hi with eq | hi
      · exact nx (eq.symm ▸ hv)
      exact (Finset.mem_erase.mp hi).1 rfl
    obtain ⟨iw,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨iv,hd⟩ := Finset.mem_erase.mp hz
    exact dis (ac ((Finset.mem_insert.mp ((Finset.mem_insert.mp hi).resolve_left iw)).resolve_left iv)) hd
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact na
    exact p.solo_misses sw _ (sub hi)
  · rw [Finset.card_insert_of_notMem nw,Finset.card_insert_of_notMem nv]
    have := p.export_size k e
    have : A.card + 1 = (C \ E).card := Finset.card_erase_add_one xe
    omega

lemma Prefix.near (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D)
    (hv_ne : ∀ q₁, q_opt = some q₁ → v ≠ q₁)
    (hx : x ∈ C) (hv : v ∈ D) (sv : N_in G C v = {x}) (nl : ¬ IsLarge G r v)
    {f : V → Fin b} (hf : ProperOn H (insert x (D.erase v)) f) {j : Fin b}
    (sz : ∀ i, tally (insert x (D.erase v)) f i = q + if j = i then 1 else 0)
    (move : Preserve H D R (zone C D ∅) (insert v (C.erase x)) b W) :
    ¬ IsLarge G r x ∧ ∀ w ∈ W, False := by
  have dis := Finset.disjoint_left.mp (p.disj k)
  have nv : v ∉ C := fun h => dis h hv
  have vx := (solo_edge sv).ne
  let A := insert v (C.erase x)
  have ind : Independent H (C.erase x) := fun _ ha _ hz =>
    p.indep k (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hz).2
  have part : Division H (zone C D ∅) A (insert x (D.erase v)) := by
    refine ⟨?_,?_,ind.insert (p.solo_misses sv)⟩
    · ext i
      by_cases h : i = x
      · subst i; simp [zone,hx]
      by_cases h' : i = v
      · subst i; simp [zone,A,hv]
      simp [zone,A,h,h']
    · rw [Finset.disjoint_left]
      intro i hi hu
      rcases Finset.mem_insert.mp hi with h | hi
      · subst i
        exact (Finset.mem_erase.mp ((Finset.mem_insert.mp hu).resolve_left vx)).1 rfl
      obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hi
      exact dis hi (Finset.mem_erase.mp ((Finset.mem_insert.mp hu).resolve_left ne)).2
  obtain ⟨a,ha,hs⟩ := p.complete k k.maximum.1.2.1 (Finset.empty_subset _) k.domain part hf move
  have ac : A.card = C.card := by
    unfold A
    rw [Finset.card_insert_of_notMem (fun h => nv (Finset.mem_erase.mp h).2),Finset.card_erase_add_one hx]
  have ax : (colorClass a X).card = (colorClass c X).card := by
    have := ha.size; have := p.cardC; omega
  have fix : ∀ i ∈ (accClasses G c S).erase X, colorClass a i = colorClass c i :=
    fun _ hi => ha.fixed _ ((k.outside _).mpr hi)
  have ia := (Finset.mem_sdiff.mp (surplus_mem_inaccClasses k.maximum.1 k.minimal.hfail)).2
  have named : ∀ i, (colorClass a (k.names i).1).card = s + if j = i then 1 else 0 := by
    intro i
    have h := hs i
    rw [sz] at h
    omega
  have hn : IsNearColoring G r s a S (k.names j).1 := by
    refine ⟨fun h => (Finset.mem_sdiff.mp (k.names j).2).2 (h ▸ mem_accClasses_self G c S),
      ha.proper,?_,by rw [named]; simp,?_⟩
    · by_cases sx : S = X
      · rw [sx,ax,← sx]; exact k.maximum.1.2.2.1
      rw [fix _ (Finset.mem_erase.mpr ⟨sx,mem_accClasses_self G c S⟩)]
      exact k.maximum.1.2.2.1
    · intro i si ji
      by_cases h : i ∈ accClasses G c S
      · have eq : (colorClass a i).card = (colorClass c i).card := by
          by_cases ix : i = X
          · subst i; exact ax
          rw [fix _ (Finset.mem_erase.mpr ⟨ix,h⟩)]
        rw [eq]; exact k.maximum.1.2.2.2.2 _ si (fun he => ia (he ▸ h))
      have hi : i ∈ inaccClasses G c S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
      obtain ⟨t,ht⟩ := k.names.surjective ⟨i,hi⟩
      have et : (k.names t).1 = i := congrArg Subtype.val ht
      have ne : j ≠ t := fun e => ji (by rw [e, et])
      have h' := named t
      rw [et] at h'
      simpa [ne] using h'
  have cz : C ⊆ zone C D ∅ := @fun _ hi => Finset.mem_union_left _
    (Finset.mem_sdiff.mpr ⟨hi,Finset.notMem_empty _⟩)
  have mark : ∀ m ∈ colorClass c X, IsMovable G c S m → m ∈ colorClass a X := by
    intro m hm mv
    have hm' : m ∈ marks G c S X := Finset.mem_filter.mpr ⟨hm,mv⟩
    have ne : m ≠ x := fun h => p.unmarked k hv sv (h ▸ hm')
    exact memC.mpr ((ha.target _ (cz (p.kept hm'))).mpr
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨ne,p.kept hm'⟩))))
  have ex : IsCleanExchange G S X c a := by
    refine ⟨fix,mark,?_⟩
    intro y hy
    obtain ⟨ay,cy⟩ := Finset.mem_sdiff.mp hy
    have yb : y ∈ Bset G c S := by
      rw [memB]
      intro h
      have hy' : y ∈ colorClass a (c y) := by
        rw [fix _ (Finset.mem_erase.mpr ⟨fun e => cy (memC.mpr e),h⟩)]
        exact memC.mpr rfl
      exact cy (memC.mpr ((memC.mp hy').symm.trans (memC.mp ay)))
    refine ⟨yb,?_,fun m hm mv e => ha.proper _ _ e
      ((memC.mp ay).trans (memC.mp (mark m hm mv)).symm)⟩
    by_cases yd : y ∈ D
    · have h := (ha.target y (Finset.mem_union_right _ yd)).mp (memC.mp ay)
      rcases Finset.mem_insert.mp h with rfl | h
      · exact nl
      exact (cy (p.centers (Finset.mem_erase.mp h).2)).elim
    exact p.removed _ yb yd
  have he := (exchange_access k.maximum k.target hn ex).1
  have hq_not_in : ∀ q₁, q_opt = some q₁ → q₁ ∉ colorClass a X \ colorClass c X := by
    intro q₁ hq hmem
    have hqD : q₁ ∈ D := hq_in q₁ hq
    have hqA := (ha.target q₁ (Finset.mem_union_right _ hqD)).mp (memC.mp (Finset.mem_sdiff.mp hmem).1)
    rcases Finset.mem_insert.mp hqA with h1 | h2
    · exact hv_ne q₁ hq h1.symm
    · exact dis (Finset.mem_erase.mp h2).2 hqD
  constructor
  · intro lg
    have h := k.keep a _ hn ex hq_not_in x (p.centers hx) lg
    have h' := (ha.target _ (cz hx)).mp h
    exact (Finset.mem_erase.mp ((Finset.mem_insert.mp h').resolve_left (Ne.symm vx))).1 rfl
  intro w hw
  have wd : w ∈ D ∧ w ∉ A := by
    rcases move with h | ⟨_,u,hu,h,_,nu,_⟩
    · rw [h] at hw; exact (Finset.notMem_empty _ hw).elim
    have wz : w = u := Finset.mem_singleton.mp (h ▸ hw)
    rw [wz]
    exact ⟨(Finset.mem_sdiff.mp hu).1,nu⟩
  have nw : a w ≠ X := fun h => wd.2 ((ha.target _ (Finset.mem_union_right _ wd.1)).mp h)
  have wb := (fixed_side he fix nw
    (fun h => memB.mp (p.payers wd.1) (by rw [h]; exact k.target.mem_acc))).mpr (p.payers wd.1)
  exact (not_meets_iff_misses ..).mpr (ha.misses _ hw)
    (Bset_meets_acc wb (by rw [he]; exact k.target.mem_acc))

section Swap
variable {f : V → Fin b}

omit [Fintype V] in
lemma tally_erase (hw : w ∈ U) (f : V → Fin b) (i : Fin b) :
    tally U f i = tally (U.erase w) f i + if f w = i then 1 else 0 := by
  have h := tally_insert (U := U.erase w) (w := w)
    (fun h => (Finset.mem_erase.mp h).1 rfl) f i
  rwa [Finset.insert_erase hw] at h

omit [Fintype V] in
lemma fiber_sum (U : Finset V) (f : V → Fin b) : ∑ i, tally U f i = U.card :=
  (Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    (s := U) (fun _ _ => Finset.mem_univ _)).symm

lemma replace_unique (hf : ExactOn H U q f) (nx : x ∉ U) (hw : w ∈ N_in H U x)
    (one : tally (N_in H U x) f (f w) ≤ 1) :
    ∃ g : V → Fin b, ExactOn H (insert x (U.erase w)) q g := by
  have wu := (mem_N_in.mp hw).2
  have free : ∀ a ∈ N_in H (U.erase w) x, f a ≠ f w := by
    intro a ha he
    obtain ⟨e,hu⟩ := mem_N_in.mp ha
    obtain ⟨ne,hu⟩ := Finset.mem_erase.mp hu
    exact ne (Finset.card_le_one.mp one a (Finset.mem_filter.mpr ⟨mem_N_in.mpr ⟨e,hu⟩,he⟩)
      w (Finset.mem_filter.mpr ⟨hw,rfl⟩))
  obtain ⟨g,hg,sz⟩ := insert_color (hf.1.mono (Finset.erase_subset _ _))
    (fun h => nx (Finset.mem_erase.mp h).2) _ free
  exact ⟨g,hg,fun i => (sz i).trans ((tally_erase wu f i).symm.trans (hf.2 i))⟩

lemma Prefix.star_or_free (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D) (hv_ne : ∀ q₁, q_opt = some q₁ → v ≠ q₁)
    (hx : x ∈ C) (hv : v ∈ D) (sv : N_in G C v = {x}) (lg : IsLarge G r x)
    (hf : ExactOn H (D.erase v) q f)
    (all : ∀ i, 1 ≤ tally (N_in H (D.erase v) x) f i) : False := by
  have nx := Finset.disjoint_left.mp (p.disj k) hx
  have dx : degIn H D x = degIn G (Bset G c S) x := by
    rw [← p.degree _ hx]
    unfold degIn; congr 1; ext i; rw [mem_N_in,mem_N_in,p.same _ hx]
  have le := k.bound (p.centers hx) (p.unmarked k hv sv)
  have e := p.old (solo_edge sv).symm
  have lt : degIn H (D.erase v) x < 2*b := by have := drop_deg hv e; omega
  let N := N_in H (D.erase v) x
  have one : ∃ i, tally N f i = 1 := by
    by_contra hn
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show 2 ≤ tally N f i by
        have hu : 1 ≤ tally N f i := all i
        have hh : tally N f i ≠ 1 := fun h => hn ⟨i,h⟩
        omega)
    rw [fiber_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
    exact (not_le.mpr lt) (by rw [Nat.mul_comm]; exact h)
  obtain ⟨i,hi⟩ := one
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < tally N f i by omega)
  obtain ⟨wn,wi⟩ := Finset.mem_filter.mp hw
  obtain ⟨we,wu⟩ := mem_N_in.mp wn
  obtain ⟨ne,wd⟩ := Finset.mem_erase.mp wu
  have xw := (p.same _ hx _).mp we
  have low := epsInt_neg_iff.mpr (ore_neighbor_low k.minimal.hadm.1 xw lg)
  obtain ⟨g,hg⟩ := replace_unique hf (fun h => nx (Finset.mem_erase.mp h).2) wn
    (by rw [wi]; exact hi.le)
  by_cases small : degIn H (insert x (D.erase v)) w < b
  · obtain ⟨j,hj⟩ := free_color small g
    have xne := we.ne
    have n : w ∉ insert x ((D.erase v).erase w) := by simp [Ne.symm xne]
    have eq : insert w (insert x ((D.erase v).erase w)) = insert x (D.erase v) := by
      have hi : insert w (insert x ((D.erase v).erase w)) =
          insert x (insert w ((D.erase v).erase w)) := by
        ext y
        simp only [Finset.mem_insert]
        exact or_left_comm
      rw [hi,Finset.insert_erase wu]
    have sub : insert x ((D.erase v).erase w) ⊆ insert x (D.erase v) :=
      Finset.insert_subset_insert x (Finset.erase_subset _ _)
    obtain ⟨a,pa,sz⟩ := insert_color hg.1 n j (fun z hz =>
      hj z (mem_N_in.mpr ⟨(mem_N_in.mp hz).1,sub (mem_N_in.mp hz).2⟩))
    rw [eq] at pa sz
    have nl : ¬ IsLarge G r v := fun h =>
      (not_lt_of_ge (Nat.le_of_lt h)) (ore_neighbor_low k.minimal.hadm.1 (solo_edge sv).symm lg)
    exact (p.near k hq_in hv_ne hx hv sv nl pa (j := j) (fun i => by rw [sz i,hg.2 i])
      (W := ∅) (Or.inl rfl)).1 lg
  have h1 := add_deg (H := H) (D.erase v) x w
  have h2 := subdeg (G := H) (v := w) (Finset.erase_subset v D)
  have h3 := p.localBound w wd
  have h4 := deg_pos hx xw.symm
  have na : ¬ H.Adj w v := by
    intro ew
    have := drop_deg hv ew
    omega
  exact p.pair k hx hv wd ne na sv (solo_of_le hx xw.symm (by omega)) hg.balanced

lemma Prefix.no_large (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D) (hv_ne : ∀ q₁, q_opt = some q₁ → v ≠ q₁)
    (hx : x ∈ C) (hv : v ∈ D) (sv : N_in G C v = {x}) : ¬ IsLarge G r x := by
  intro lg
  obtain ⟨f,hf⟩ := p.delete k hv
  by_cases all : ∀ i, 1 ≤ tally (N_in H (D.erase v) x) f i
  · exact p.star_or_free k hq_in hv_ne hx hv sv lg hf all
  push Not at all
  obtain ⟨i,hi⟩ := all
  have free : ∀ a ∈ N_in H (D.erase v) x, f a ≠ i := fun a ha e =>
    (not_le.mpr hi) (Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,e⟩⟩)
  have nx := Finset.disjoint_left.mp (p.disj k) hx
  obtain ⟨g,hg,sz⟩ := insert_color hf.1 (fun h => nx (Finset.mem_erase.mp h).2) i free
  have nl : ¬ IsLarge G r v := by
    have h := ore_neighbor_low k.minimal.hadm.1 (solo_edge sv).symm lg
    unfold IsLow at h; unfold IsLarge; omega
  exact (p.near k hq_in hv_ne hx hv sv nl hg (j := i) (fun a => by rw [sz a,hf.2 a])
    (W := ∅) (Or.inl rfl)).1 lg

lemma Prefix.sees_all (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D) (hv_ne : ∀ q₁, q_opt = some q₁ → v ≠ q₁)
    (hb : 3 ≤ b) (hx : x ∈ C) (reg : IsRegular G r x)
    (hv : v ∈ D) (hw : w ∈ D) (nw : w ∉ R) (ne : w ≠ v) (na : ¬ H.Adj w v)
    (sv : N_in G C v = {x}) (sw : N_in G C w = {x}) (hf : ExactOn H (D.erase v) q f) :
    ∀ i, 1 ≤ tally (N_in H (D.erase v) x) f i := by
  intro i
  by_contra hn
  have free : ∀ a ∈ N_in H (D.erase v) x, f a ≠ i := fun a ha e =>
    hn (Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,e⟩⟩)
  have dis := Finset.disjoint_left.mp (p.disj k)
  obtain ⟨g,hg,sz⟩ := insert_color hf.1 (fun h => dis hx (Finset.mem_erase.mp h).2) i free
  have nl : ¬ IsLarge G r v := by
    have := epsInt_add_le_zero k.minimal.hadm.1 (solo_edge sv)
    have := epsInt_eq_zero_iff.mpr reg
    rw [← epsInt_pos_iff]; omega
  have move : Preserve H D R (zone C D ∅) (insert v (C.erase x)) b {w} := by
    refine Or.inr ⟨hb,w,Finset.mem_sdiff.mpr ⟨hw,nw⟩,rfl,Finset.mem_union_right _ hw,?_,?_⟩
    · intro h
      exact dis (Finset.mem_erase.mp ((Finset.mem_insert.mp h).resolve_left ne)).2 hw
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact na
    exact p.solo_misses sw _ ha
  exact (p.near k hq_in hv_ne hx hv sv nl hg (j := i) (fun a => by rw [sz a,hf.2 a]) move).2
    w (Finset.mem_singleton_self _)

lemma Prefix.unrecorded (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D) (hv_ne : ∀ q₁, q_opt = some q₁ → v ≠ q₁)
    (hb : 3 ≤ b) (hx : x ∈ C) (reg : IsRegular G r x) (dx : degIn G D x = b+1)
    (hv : v ∈ D) (hw : w ∈ D) (nw : w ∉ R) (ne : w ≠ v)
    (sv : N_in G C v = {x}) (sw : N_in G C w = {x}) : H.Adj w v := by
  by_contra na
  obtain ⟨f,hf⟩ := p.delete k hv
  have all := p.sees_all k hq_in hv_ne hb hx reg hv hw nw ne na sv sw hf
  have d : degIn H D x = b+1 := by
    rw [← dx]; unfold degIn; congr 1; ext i; rw [mem_N_in,mem_N_in,p.same _ hx]
  have sz := drop_deg hv (p.old (solo_edge sv).symm)
  have wn : w ∈ N_in H (D.erase v) x :=
    mem_N_in.mpr ⟨p.old (solo_edge sw).symm,Finset.mem_erase.mpr ⟨ne,hw⟩⟩
  have one := sum_lower (U := Finset.univ) (fun i _ => all i) (Finset.mem_univ (f w))
  rw [fiber_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at one
  have nx := Finset.disjoint_left.mp (p.disj k) hx
  obtain ⟨_,h⟩ := replace_unique hf (fun h => nx (Finset.mem_erase.mp h).2) wn
    (by unfold degIn at d sz; omega)
  exact p.pair k hx hv hw ne na sv sw h.balanced

end Swap

variable {o : Option (PortShortening V)}

omit [DecidableRel H.Adj] in
lemma Cut.nonlarge (d : Cut G H C D (marks G c S X) r b x T)
    (k : Selected G s b c S I X q_opt) (hv : v ∈ T) : epsInt G r v ≤ 0 := by
  have := epsInt_add_le_zero k.minimal.hadm.1 (solo_edge (d.solo _ hv))
  have := epsInt_eq_zero_iff.mpr d.regular
  omega

lemma Cut.internal (d : Cut G H C D (marks G c S X) r b x T)
    (hv : v ∈ T) : degIn H T v + 1 = b := by
  have eq : N_in H T v = T.erase v := by
    ext a
    rw [mem_N_in,Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.symm.ne,h.2⟩, fun h => ⟨d.clique _ hv _ h.2 (Ne.symm h.1),h.2⟩⟩
  rw [degIn,eq,Finset.card_erase_add_one hv,d.size]

lemma Prefix.bounds (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (d : Cut G H C D (marks G c S X) r b x T) :
    PortBounds H D T b (epsInt G r) ∧ OnePort (Boundary H (D \ T)) (insert x T) := by
  have le : ∀ t ∈ T, (degIn H (D \ T) t : ℤ) ≤ 1 + epsInt G r t := by
    intro t ht
    have := d.internal ht
    have := p.internal _ (d.sub ht)
    have := split_deg (H := H) d.sub t
    omega
  constructor
  · refine ⟨d.sub,p.internal,p.sign,?_⟩
    intro t ht z hz e
    have := deg_pos hz e
    have := le _ ht
    have := p.sign _ (d.sub ht) _ (Finset.mem_sdiff.mp hz).1 e
    omega
  · intro t ht a z ha hz
    refine unique (G := H) (A := D \ T) (v := t) ?_ ha.2 ha.1 hz.2 hz.1
    rcases Finset.mem_insert.mp ht with eq | ht
    · subst t
      have ds : degIn H D x = b+1 := by
        rw [← d.degree]; unfold degIn; congr 1; ext i
        rw [mem_N_in,mem_N_in,p.same _ d.center]
      have sub : T ⊆ N_in H T x := @fun _ hi =>
        mem_N_in.mpr ⟨p.old (solo_edge (d.solo _ hi)).symm,hi⟩
      have hle : T.card ≤ degIn H T x := Finset.card_le_card sub
      have := split_deg (H := H) d.sub x
      have := d.size
      omega
    have := le _ ht
    have := d.nonlarge k ht
    omega

lemma Prefix.cut_misses (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (d : Cut G H C D (marks G c S X) r b x T) :
    ∀ t ∈ insert x T, Misses H (C.erase x) t := by
  intro t ht
  rcases Finset.mem_insert.mp ht with eq | ht
  · rw [eq]; exact fun _ h => p.indep k d.center (Finset.mem_erase.mp h).2
  exact p.solo_misses (d.solo _ ht)

lemma Prefix.step_exists (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (d : Cut G H C D (marks G c S X) r b x T) :
    ∃ (J : SimpleGraph V) (dJ : DecidableRel J.Adj) (o : Option (PortShortening V)),
      letI : DecidableRel J.Adj := dJ
      Step G r b (marks G c S X) C D H J x T o := by
  obtain ⟨f,hf⟩ := p.proper
  obtain ⟨bd,one⟩ := p.bounds k d
  by_cases full : ∀ t ∈ T, ∃ a ∈ D \ T, H.Adj t a
  · obtain ⟨i,a,j,z,h,hc⟩ := choose_ports bd k.two p.clean hf d.size d.clique full
    refine ⟨joinPort H a z,inferInstance,some ⟨i,a,j,z⟩,d,⟨f,hf,.edge h⟩,
      by intro _ _ e; exact Or.inl e,?_,fun t _ => h.nonincrease d.sub t,fun t _ => h.gain t,hc,
      h.sign bd,one,p.cut_misses k d,?_⟩
    · intro y hy t
      have nd := Finset.disjoint_left.mp (p.disj k) hy
      have ya : y ≠ a := fun he => nd (he.symm ▸ (Finset.mem_sdiff.mp h.hp).1)
      have yz : y ≠ z := fun he => nd (he.symm ▸ (Finset.mem_sdiff.mp h.hp').1)
      exact ⟨fun e => (p.same _ hy _).mp (join_old e (Or.inl ya) (Or.inl yz)),
        fun e => Or.inl (p.old e)⟩
    · intro n g P pg
      exact noCommon_distinct one (Finset.mem_insert.mpr (Or.inr h.ht))
        (Finset.mem_insert.mpr (Or.inr h.ht')) ⟨h.e,h.hp⟩ ⟨h.e',h.hp'⟩
        (pg _ h.hp _ h.hp' (Or.inr ⟨h.ne,Or.inl ⟨rfl,rfl⟩⟩))
  push Not at full
  obtain ⟨t,ht,miss⟩ := full
  refine ⟨H,inferInstance,none,d,⟨f,hf,.missing t ht miss⟩,le_rfl,p.same,
    fun _ _ => subdeg Finset.sdiff_subset,fun _ _ => Nat.le_succ _,?_,
    fun _ ha _ hz => p.sign _ (Finset.mem_sdiff.mp ha).1 _ (Finset.mem_sdiff.mp hz).1,
    one,p.cut_misses k d,?_⟩
  · by_contra hn
    obtain ⟨A,B,h⟩ := of_unclean hn
    obtain ⟨i,hi,j,hj,ne⟩ := h.fresh p.ore p.clean Finset.sdiff_subset
    exact ne (h.cross _ hi _ hj)
  · intro n g P _
    exact noCommon_missing (Finset.mem_insert.mpr (Or.inr ht)) (fun a e => miss a e.2 e.1)

lemma Cut.missed (d : Cut G H C D (marks G c S X) r b x T)
    (p : Prefix G s b c S X l q C D H R) (hw : w ∈ D \ T) :
    ∃ v ∈ T, ¬ H.Adj w v := by
  obtain ⟨f,hf⟩ := p.proper
  obtain ⟨v,hv,eq⟩ := color_onto d.size (f := f) (fun i hi j hj he =>
    byContradiction fun ne => hf _ (d.sub hi) _ (d.sub hj) (d.clique _ hi _ hj ne) he) (f w)
  exact ⟨v,hv,fun e => hf _ (Finset.mem_sdiff.mp hw).1 _ (d.sub hv) e eq.symm⟩

lemma Cut.record_contact (d : Cut G H C D (marks G c S X) r b x T)
    (p : Prefix G s b c S X l q C D H R)
    (hw : w ∈ D \ T) (h : b ≤ degIn H (insert x T) w) :
    G.Adj w x ∧ degIn H T w + 1 = b := by
  obtain ⟨v,hv,ne⟩ := d.missed p hw
  have sub : N_in H T w ⊆ T.erase v := @fun _ hi =>
    Finset.mem_erase.mpr ⟨fun e => ne (e ▸ (mem_N_in.mp hi).1),(mem_N_in.mp hi).2⟩
  have le : degIn H T w ≤ (T.erase v).card := Finset.card_le_card sub
  have := Finset.card_erase_add_one hv
  have := d.size
  have := add_deg (H := H) T x w
  refine ⟨?_,by omega⟩
  by_contra hn
  have sub' : N_in H (insert x T) w ⊆ N_in H T w := by
    intro a ha
    obtain ⟨e,ha⟩ := mem_N_in.mp ha
    refine mem_N_in.mpr ⟨e,(Finset.mem_insert.mp ha).resolve_left ?_⟩
    intro eq; subst a
    exact hn ((p.same _ d.center _).mp e.symm).symm
  have hle : degIn H (insert x T) w ≤ degIn H T w := Finset.card_le_card sub'
  omega

lemma Prefix.record_sparse (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D) (hT_avoid : ∀ q₁, q_opt = some q₁ → q₁ ∉ T)
    (h : Step G r b (marks G c S X) C D H J x T o)
    (hw : w ∈ record H D T R x b) : degIn J (D \ T) w ≤ 1 ∧ 0 ≤ epsInt G r w := by
  obtain ⟨hw,hh⟩ := Finset.mem_filter.mp hw
  by_cases hr : w ∈ R
  · exact ⟨(h.nonincrease _ hw).trans (p.sparse _ hr).1,(p.sparse _ hr).2⟩
  obtain ⟨hb,seen⟩ := hh.resolve_left hr
  obtain ⟨wx,wt⟩ := h.cut.record_contact p hw seen
  have wd := (Finset.mem_sdiff.mp hw).1
  have sign := epsInt_add_le_zero k.minimal.hadm.1 wx
  have reg := epsInt_eq_zero_iff.mpr h.cut.regular
  obtain ⟨v,hv,miss⟩ := h.cut.missed p hw
  have two : 2 ≤ degIn G C w := by
    by_contra hn
    have ne : w ≠ v := fun e => (Finset.mem_sdiff.mp hw).2 (e.symm ▸ hv)
    exact miss (p.unrecorded k hq_in (fun q₁ hq hEq => hT_avoid q₁ hq (hEq ▸ hv)) hb h.cut.center h.cut.regular h.cut.degree
      (h.cut.sub hv) wd hr ne (h.cut.solo _ hv) (solo_of_le h.cut.center wx (by omega)))
  have := p.localBound _ wd
  have := split_deg (H := H) h.cut.sub w
  have := h.gain _ hw
  omega

lemma Prefix.next (p : Prefix G s b c S X l (q+1) C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D) (hT_avoid : ∀ q₁, q_opt = some q₁ → q₁ ∉ T)
    (h : Step G r b (marks G c S X) C D H J x T o) :
    Prefix G s b c S X (l ++ [⟨x,T,o⟩]) q (C.erase x) (D \ T) J (record H D T R x b) := by
  have d := h.cut
  refine ⟨.snoc p.trace h,h.lifts (p.disj k) k.two k.pal p.lift,
    (Finset.erase_subset _ _).trans p.centers,Finset.sdiff_subset.trans p.payers,?_,?_,?_,?_,?_,?_,?_,
    p.old.trans h.old,fun _ hi => h.centers _ (Finset.mem_erase.mp hi).2,h.sign,?_,?_,?_,
    h.clean,Finset.filter_subset _ _,fun _ hw => p.record_sparse k hq_in hT_avoid h hw⟩
  · exact @fun _ hm => Finset.mem_erase.mpr ⟨fun e => d.unmarked (e ▸ hm),p.kept hm⟩
  · intro i hi ge
    refine Finset.mem_erase.mpr ⟨?_,p.high i hi ge⟩
    intro e; subst i
    rw [← p.degree _ d.center,d.degree] at ge; omega
  · intro i hi
    rw [← p.degree _ (Finset.mem_erase.mp hi).2]
    unfold degIn; congr 1; ext z
    rw [mem_N_in,mem_N_in,Finset.mem_sdiff]
    refine ⟨fun h' => ⟨h'.1,h'.2.1⟩,fun h' => ⟨h'.1,h'.2,?_⟩⟩
    exact fun ht => h.miss _ (Finset.mem_insert.mpr (Or.inr ht)) _ hi (p.old h'.1.symm)
  · intro i hi hn
    by_cases hd : i ∈ D
    · have ht : i ∈ T := byContradiction fun he => hn (Finset.mem_sdiff.mpr ⟨hd,he⟩)
      exact fun lg => (not_lt_of_ge (d.nonlarge k ht)) (epsInt_pos_iff.mpr lg)
    exact p.removed _ hi hd
  · have hc := p.cardD
    rw [Nat.mul_succ] at hc
    have := Finset.card_sdiff_add_card_eq_card d.sub
    have := d.size
    omega
  · have := p.cardC; have := Finset.card_erase_add_one d.center; omega
  · have := p.length
    rw [List.length_append]
    change l.length + 1 + q = s
    omega
  · intro i hi
    have := p.localBound _ (Finset.mem_sdiff.mp hi).1
    have := h.nonincrease i hi
    have := subdeg (G := G) (v := i) (Finset.erase_subset x C)
    omega
  · intro i hi
    have := p.internal _ (Finset.mem_sdiff.mp hi).1
    have := h.nonincrease i hi
    omega
  · obtain ⟨f,hf,hu⟩ := h.update
    cases hu with
    | missing => exact ⟨f,hf.mono Finset.sdiff_subset⟩
    | edge pair => exact ⟨f,pair.proper hf⟩

def Exhausted (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph V)
    (C D M : Finset V) (r b : ℕ) := ∀ x T, ¬ Cut G H C D M r b x T

def ExhaustedAvoid (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph V)
    (C D M : Finset V) (r b : ℕ) (q_opt : Option V) :=
  ∀ x T, (∀ q₁, q_opt = some q₁ → q₁ ∉ T) → ¬ Cut G H C D M r b x T

lemma Prefix.exhaust_avoid (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D) :
    ∃ (l' : List (CliqueStep V)) (n : ℕ) (A B F : Finset V) (J : SimpleGraph V)
      (dJ : DecidableRel J.Adj),
      letI : DecidableRel J.Adj := dJ
      Prefix G s b c S X l' n A B J F ∧ ExhaustedAvoid G J A B (marks G c S X) r b q_opt ∧
      (∀ q₁, q_opt = some q₁ → q₁ ∈ B) := by
  induction q generalizing l C D H R with
  | zero =>
    refine ⟨l,0,C,D,R,H,inferInstance,p,fun x T _ d => ?_,hq_in⟩
    have := Finset.card_le_card d.sub
    have := d.size
    have := k.two
    have sz := p.cardD
    rw [Nat.mul_zero] at sz
    omega
  | succ q ih =>
    by_cases h : ExhaustedAvoid G H C D (marks G c S X) r b q_opt
    · exact ⟨l,q+1,C,D,R,H,inferInstance,p,h,hq_in⟩
    unfold ExhaustedAvoid at h
    push Not at h
    obtain ⟨x,T,hT_avoid,d⟩ := h
    obtain ⟨J,dec,o,h'⟩ := p.step_exists k d
    let _ : DecidableRel J.Adj := dec
    exact ih (H := J) (l := _) (C := _) (D := _) (R := _) (p.next k hq_in hT_avoid h')
      (fun q₁ hq => Finset.mem_sdiff.mpr ⟨hq_in q₁ hq, hT_avoid q₁ hq⟩)

lemma Prefix.exhaust (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X none) :
    ∃ (l' : List (CliqueStep V)) (n : ℕ) (A B F : Finset V) (J : SimpleGraph V)
      (dJ : DecidableRel J.Adj),
      letI : DecidableRel J.Adj := dJ
      Prefix G s b c S X l' n A B J F ∧ Exhausted G J A B (marks G c S X) r b := by
  obtain ⟨l',n,A,B,F,J,dJ,p',stop,_⟩ := p.exhaust_avoid k (fun _ h => by simp at h)
  exact ⟨l',n,A,B,F,J,dJ,p',fun x T => stop x T (fun _ h => by simp at h)⟩

lemma Prefix.star_bound (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D) (hv_ne : ∀ q₁, q_opt = some q₁ → v ≠ q₁)
    (hx : x ∈ C) (reg : IsRegular G r x) (dx : degIn G D x = b+1)
    (hv : v ∈ D) (sv : N_in G C v = {x})
    (safe : ∀ a ∈ (D.erase v).erase w, N_in G C a = {x} → 3 ≤ b ∨ H.Adj a v)
    (ha : u ∈ (D.erase v).erase w) :
    (degIn H (star D x v w) u : ℤ) ≤ (b : ℤ) + epsInt G r u := by
  obtain ⟨uv,ud⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp ha).2
  have sub : (D.erase v).erase w ⊆ D.erase v := Finset.erase_subset _ _
  have h1 := subdeg (G := H) (v := u) sub
  have h2 := subdeg (G := H) (v := u) (Finset.erase_subset v D)
  have h3 := p.internal _ ud
  unfold star
  by_cases e : H.Adj u x
  · have ux := ((p.same _ hx _).mp e.symm).symm
    have := epsInt_add_le_zero k.minimal.hadm.1 ux
    have := epsInt_eq_zero_iff.mpr reg
    have := p.localBound _ ud
    have := deg_pos hx ux
    have := add_deg (H := H) ((D.erase v).erase w) x u
    by_contra hn
    have su := solo_of_le hx ux (by omega)
    rcases safe _ ha su with hb | huv_adj
    · have nr : u ∉ R := by
        intro hu
        have := p.sparse _ hu
        omega
      have := drop_deg hv (p.unrecorded k hq_in hv_ne hb hx reg dx hv ud nr uv sv su)
      omega
    · have := drop_deg hv huv_adj
      omega
  have le : degIn H (insert x ((D.erase v).erase w)) u ≤ degIn H ((D.erase v).erase w) u := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨ez,hz⟩ := mem_N_in.mp hz
    exact mem_N_in.mpr ⟨ez,(Finset.mem_insert.mp hz).resolve_left (fun he => e (he ▸ ez))⟩
  omega

lemma Prefix.star_balance (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D) (hv_ne : ∀ q₁, q_opt = some q₁ → v ≠ q₁)
    (hx : x ∈ C) (reg : IsRegular G r x) (dx : degIn G D x = b+1)
    (hv : v ∈ D) (hw : w ∈ D) (ne : w ≠ v)
    (sv : N_in G C v = {x}) (sw : N_in G C w = {x})
    (safe : ∀ a ∈ (D.erase v).erase w, N_in G C a = {x} → 3 ≤ b ∨ H.Adj a v) :
    EquitablyColorableFin (H.induce (star D x v w : Set V)) b := by
  let U := (D.erase v).erase w
  let Y := insert x U
  have sub : U ⊆ D := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have nx : x ∉ D := Finset.disjoint_left.mp (p.disj k) hx
  have xu : x ∉ U := fun h => nx (sub h)
  have d : degIn H D x = b+1 := by
    rw [← dx]; unfold degIn; congr 1; ext i; rw [mem_N_in,mem_N_in,p.same _ hx]
  have lt : degIn H U x < b := by
    have := drop_deg hv (p.old (solo_edge sv).symm)
    have := drop_deg (Finset.mem_erase.mpr ⟨ne,hw⟩) (p.old (solo_edge sw).symm)
    unfold U; omega
  have xl : degIn H Y x < b := by
    have le : degIn H Y x ≤ degIn H U x := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨e,hi⟩ := mem_N_in.mp hi
      exact mem_N_in.mpr ⟨e,(Finset.mem_insert.mp hi).resolve_left e.symm.ne⟩
    omega
  have bd : ∀ a ∈ U, (degIn H Y a : ℤ) ≤ (b : ℤ) + epsInt G r a :=
    fun _ ha => p.star_bound k hq_in hv_ne hx reg dx hv sv safe ha
  have strict : ∀ i ∈ Y, H.Adj x i → degIn H Y x + degIn H Y i < 2*b := by
    intro i hi e
    have := bd _ ((Finset.mem_insert.mp hi).resolve_left e.symm.ne)
    have := epsInt_add_le_zero k.minimal.hadm.1 ((p.same _ hx _).mp e)
    have := epsInt_eq_zero_iff.mpr reg
    omega
  have ore : OreOn H Y b := by
    intro a ha i hi e
    by_cases ax : a = x
    · subst a; exact (strict _ hi e).le
    by_cases ix : i = x
    · subst i; rw [add_comm]; exact (strict _ ha e.symm).le
    have au := (Finset.mem_insert.mp ha).resolve_left ax
    have iu := (Finset.mem_insert.mp hi).resolve_left ix
    have := bd _ au
    have := bd _ iu
    have := p.sign _ (sub au) _ (sub iu) e
    omega
  have hc : CleanOn H Y b := by
    by_contra hn
    obtain ⟨A,B,h⟩ := of_unclean hn
    have tight : ∀ a ∈ A, ∀ i ∈ B, degIn H Y a + degIn H Y i = 2*b := by
      intro a ha i hi
      unfold degIn
      rw [(h.tight ore ha hi).1,(h.tight ore ha hi).2,add_comm,h.size]
    obtain ⟨a,ha⟩ := Finset.card_pos.mp h.pos
    obtain ⟨z,hz⟩ := Finset.card_pos.mp h.pos'
    have xa : x ∉ A := fun mem => (strict z (h.right hz) (h.cross _ mem _ hz)).ne
      (tight _ mem _ hz)
    have xb : x ∉ B := fun mem => (strict a (h.left ha) (h.cross _ ha _ mem).symm).ne
      ((Nat.add_comm _ _).trans (tight _ ha _ mem))
    exact Block.impossible (H := H) (A := A) (B := B)
      ⟨@fun _ hi => sub ((Finset.mem_insert.mp (h.left hi)).resolve_left (fun e => xa (e ▸ hi))),
       @fun _ hi => sub ((Finset.mem_insert.mp (h.right hi)).resolve_left (fun e => xb (e ▸ hi))),
       h.odd,h.pos,h.pos',h.size,h.cross⟩ p.ore p.clean
  obtain ⟨f,hf⟩ := p.proper
  obtain ⟨i,hi⟩ := free_color lt f
  obtain ⟨g,hg,_⟩ := insert_color (hf.mono sub) xu i hi
  exact balance_sub k.minimal k.two k.br ore hg hc (Finset.Subset.refl _)

section Two

/-- A three-leaf star saturates the Ore bound at two colors. -/
lemma max_two (ho : OreOn H D 2) (hc : CleanOn H D 2) (hv : v ∈ D) :
    degIn H D v ≤ 2 := by
  by_contra hn
  have sz : degIn H D v = 3 := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < degIn H D v by omega)
    obtain ⟨e,hd⟩ := mem_N_in.mp hz
    have := ho _ hv _ hd e
    have := deg_pos hv e.symm
    omega
  exact Block.impossible (A := {v}) (B := N_in H D v)
    ⟨Finset.singleton_subset_iff.mpr hv,@fun _ h => (mem_N_in.mp h).2,
      by rw [Finset.card_singleton]; exact ⟨0,rfl⟩,by simp,
      show 1 ≤ degIn H D v by omega,by rw [Finset.card_singleton]; unfold degIn at sz; omega,
      fun _ h _ hz => by rw [Finset.mem_singleton.mp h]; exact (mem_N_in.mp hz).1⟩ ho hc

def ClosedIn (H : SimpleGraph V) (U A : Finset V) :=
  ∀ i ∈ A, ∀ j ∈ U, H.Adj i j → j ∈ A

structure Piece (H : SimpleGraph V) (U A : Finset V) : Prop where
  sub : A ⊆ U
  closed : ClosedIn H U A
  conn : (H.induce (A : Set V)).Connected

omit [Fintype V] [DecidableRel H.Adj] in
lemma piece_at (H : SimpleGraph V) (hv : v ∈ U) : ∃ A, Piece H U A ∧ v ∈ A := by
  let P := H.induce (U : Set V)
  let r : (U : Set V) := ⟨v,hv⟩
  let A := U.filter (fun i => ∃ h : i ∈ U, P.Reachable r ⟨i,h⟩)
  have sub : A ⊆ U := Finset.filter_subset _ _
  have mem : ∀ i : (U : Set V), i.1 ∈ A ↔ P.Reachable r i := by
    intro i
    constructor
    · intro h; obtain ⟨_,hi⟩ := (Finset.mem_filter.mp h).2; exact hi
    exact fun h => Finset.mem_filter.mpr ⟨i.2,i.2,h⟩
  have va : v ∈ A := (mem r).mpr ⟨.nil⟩
  refine ⟨A,⟨sub,?_,?_⟩,va⟩
  · intro i hi j hj e
    exact (mem ⟨j,hj⟩).mpr (((mem ⟨i,sub hi⟩).mp hi).trans
      (show P.Adj ⟨i,sub hi⟩ ⟨j,hj⟩ from e).reachable)
  · have : Nonempty (A : Set V) := ⟨⟨v,va⟩⟩
    let S : Set (U : Set V) := {i | i.1 ∈ A}
    let emb : P.induce S →g H.induce (A : Set V) :=
      { toFun := fun i => ⟨i.1.1,i.2⟩
        map_rel' := id }
    have reach : ∀ a : (A : Set V), (H.induce (A : Set V)).Reachable ⟨v,va⟩ a := by
      intro a
      obtain ⟨p⟩ := (mem ⟨a.1,sub a.2⟩).mp a.2
      have inside : ∀ i ∈ p.support, i ∈ S := fun i hi =>
        (mem i).mpr (p.takeUntil i hi).reachable
      exact (Walk.induce S p inside).reachable.map emb
    exact ⟨fun a z => (reach a).symm.trans (reach z)⟩

omit [Fintype V] [DecidableRel H.Adj] in
lemma Piece.separate (a : Piece H U A) (z : Piece H U B) (hb : v ∈ B) (na : v ∉ A) :
    Disjoint A B := by
  have walk : ∀ {i j : (B : Set V)}, (H.induce (B : Set V)).Walk i j → i.1 ∈ A → j.1 ∈ A := by
    intro i j path
    induction path with
    | nil => exact id
    | @cons i t j e _ ih => exact fun hi => ih (a.closed _ hi _ (z.sub t.2) e)
  rw [Finset.disjoint_left]
  intro t ht hb'
  obtain ⟨path⟩ := z.conn ⟨t,hb'⟩ ⟨v,hb⟩
  exact na (walk path ht)

variable {f g₂ : V → Fin 2}

lemma binary_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  exact Or.inr (Fin.ext h)

lemma binary_pair {i j : Fin 2} (ne : i ≠ j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  rcases binary_cases i with rfl | rfl <;> rcases binary_cases j with rfl | rfl
  · exact (ne rfl).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  exact (ne rfl).elim

lemma binary_cover {i j : Fin 2} (ne : i ≠ j) (z : Fin 2) : z = i ∨ z = j := by
  rcases binary_pair ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact binary_cases z
  exact (binary_cases z).elim Or.inr Or.inl

lemma binary_alt {i j : Fin 2} (ne : i ≠ j) (z : Fin 2) : i = z ↔ j ≠ z :=
  ⟨fun e h => ne (e.trans h.symm),
    fun h => ((binary_cover ne z).resolve_right (Ne.symm h)).symm⟩

omit [Fintype V] [DecidableRel H.Adj] in
lemma Piece.same_color (h : Piece H U A) (hu : u ∈ A) (hv : v ∈ A)
    (hf : ProperOn H U f) (hg : ProperOn H U g₂) (e : f u = f v) : g₂ u = g₂ v := by
  have walk : ∀ {i j : (A : Set V)}, (H.induce (A : Set V)).Walk i j →
      (f i.1 = f j.1 ↔ g₂ i.1 = g₂ j.1) := by
    intro i j path
    induction path with
    | nil => exact iff_of_true rfl rfl
    | @cons i t j edge _ ih =>
      have e₁ := hf _ (h.sub i.2) _ (h.sub t.2) edge
      have e₂ := hg _ (h.sub i.2) _ (h.sub t.2) edge
      exact (binary_alt e₁ _).trans ((not_congr ih).trans (binary_alt e₂ _).symm)
  obtain ⟨path⟩ := h.conn ⟨u,hu⟩ ⟨v,hv⟩
  exact (walk path).mp e

lemma Piece.total (h : Piece H U A) :
    2 * (A.card - 1) ≤ ∑ i ∈ A, degIn H A i := by
  have le := sum_degrees_ge_two_mul_pred_of_connected _ h.conn
  have sz : Fintype.card ↥(A : Set V) = A.card := by
    simp only [Finset.coe_sort_coe,Fintype.card_coe]
  rw [sz] at le
  refine le.trans (le_of_eq ?_)
  exact Finset.sum_bij (fun i _ => i.1) (fun i _ => i.2)
    (fun _ _ _ _ eq => Subtype.ext eq)
    (fun i hi => ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩)
    (fun i _ => degree_induce_eq_degIn H A i)

lemma Piece.capacity (h : Piece H U A) (dis : Disjoint U T) (sub : U ∪ T ⊆ D)
    (bd : ∀ i ∈ D, degIn H D i ≤ 2) : ∑ t ∈ T, degIn H A t ≤ 2 := by
  have ac : Disjoint A T := Disjoint.mono h.sub (Finset.Subset.refl _) dis
  have su : A ∪ T ⊆ D := by
    intro i hi
    exact sub (Finset.mem_union.mpr ((Finset.mem_union.mp hi).imp_left (fun a => h.sub a)))
  have le := Finset.sum_le_sum (s := A) (fun i hi =>
    (subdeg (G := H) (v := i) su).trans (bd _ (su (Finset.mem_union_left _ hi))))
  simp_rw [degIn_union_disjoint H ac] at le
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at le
  rw [count_edges]
  have := h.total
  omega

/-- A neighbor of a deleted vertex is on a weakly larger shore.
Connectedness bounds the total deficit in degree by two. -/
lemma Piece.shore (h : Piece H U A) (hf : ProperOn H U f)
    (bd : ∀ i ∈ A, degIn H A i ≤ 2) (hv : v ∈ A) (hl : degIn H A v ≤ 1)
    {i j : Fin 2} (hi : f v = i) (ne : i ≠ j) :
    tally A f j ≤ tally A f i ∧ tally A f i ≤ tally A f j + 1 := by
  let P := A.filter (fun z => f z = i)
  let Q := A.filter (fun z => f z = j)
  have hd : Disjoint P Q := Finset.disjoint_left.mpr @fun _ a z =>
    ne ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp z).2)
  have he : P ∪ Q = A := by
    ext z
    simp only [P,Q,Finset.mem_union,Finset.mem_filter]
    by_cases hz : z ∈ A
    · exact iff_of_true ((binary_cover ne (f z)).imp (fun e => ⟨hz,e⟩) (fun e => ⟨hz,e⟩)) hz
    simp [hz]
  have equal : ∑ a ∈ P, degIn H A a = ∑ z ∈ Q, degIn H A z := by
    have side : ∀ t l : Fin 2, t ≠ l →
        (∑ z ∈ A.filter (fun y => f y = t), degIn H A z) =
          ∑ z ∈ A.filter (fun y => f y = t), degIn H (A.filter (fun y => f y = l)) z := by
      intro t l nt
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨za,zt⟩ := Finset.mem_filter.mp hz
      unfold degIn; congr 1; ext y
      rw [mem_N_in,mem_N_in,Finset.mem_filter]
      refine ⟨fun e => ⟨e.1,e.2,?_⟩,fun e => ⟨e.1,e.2.1⟩⟩
      have neq := hf _ (h.sub za) _ (h.sub e.2) e.1
      have neq' : t ≠ f y := fun he => neq (zt.trans he)
      exact ((binary_alt (Ne.symm nt) _).mpr neq').symm
    exact (side i j ne).trans ((count_edges H Q P).trans (side j i (Ne.symm ne)).symm)
  have sz := Finset.card_union_of_disjoint hd
  rw [he] at sz
  have tot := h.total
  have sum : (∑ z ∈ A, degIn H A z) = (∑ z ∈ P, degIn H A z) + ∑ z ∈ Q, degIn H A z := by
    rw [← Finset.sum_union hd,he]
  have vp : v ∈ P := Finset.mem_filter.mpr ⟨hv,hi⟩
  have lp := sum_lower (a := degIn H A) (b := fun _ => 2)
    (U := P) (fun z hz => bd z (Finset.mem_filter.mp hz).1) vp
  have lq := Finset.sum_le_sum (s := Q) (fun z hz => bd z (Finset.mem_filter.mp hz).1)
  rw [Finset.sum_const,smul_eq_mul] at lp lq
  change Q.card ≤ P.card ∧ P.card ≤ Q.card + 1
  omega

def flip (A : Finset V) (f : V → Fin 2) (z : V) :=
  if z ∈ A then Fin.rev (f z) else f z

omit [Fintype V] [DecidableRel H.Adj] in
lemma flip_exact (hf : ExactOn H U q f) (sub : A ⊆ U) (hc : ClosedIn H U A)
    (bal : tally A f 0 = tally A f 1) : ExactOn H U q (flip A f) := by
  constructor
  · intro a ha z hz e
    by_cases ay : a ∈ A
    · have zy := hc _ ay _ hz e
      simp only [flip,ay,zy,↓reduceIte]
      intro he
      exact hf.1 _ ha _ hz e (by simpa using congrArg Fin.rev he)
    have zy : z ∉ A := fun h => ay (hc _ h _ ha e.symm)
    simp only [flip,ay,zy,↓reduceIte]; exact hf.1 _ ha _ hz e
  intro i
  have eq : tally A (flip A f) i = tally A f (Fin.rev i) := by
    unfold tally; congr 1; ext z
    rw [Finset.mem_filter,Finset.mem_filter]
    apply and_congr_right
    intro hz
    simp only [flip,hz,↓reduceIte]
    exact ⟨fun e => by rw [← e,Fin.rev_rev], fun e => by rw [e,Fin.rev_rev]⟩
  have same : tally A f (Fin.rev i) = tally A f i := by
    rcases binary_cases i with rfl | rfl
    · exact bal.symm
    exact bal
  have dis : Disjoint (U \ A) A := Finset.disjoint_left.mpr @fun _ h => (Finset.mem_sdiff.mp h).2
  have out : ∀ z ∈ U \ A, flip A f z = f z := fun z hz => by
    simp [flip,(Finset.mem_sdiff.mp hz).2]
  rw [← hf.2 i,← diff_union sub, tally_union dis,tally_union dis,
    eq,same,tally_congr out]

/-- If no solo can be restored then both colors occur at each solo,
so each occurs exactly once. Its two contacts lie in different components
by the old bipartition. -/
def SplitAll (H : SimpleGraph V) (U T : Finset V) (q : ℕ) :=
  ∀ f : V → Fin 2, ExactOn H U q f → ∀ t ∈ T, ∀ i, ∃ a ∈ U, H.Adj t a ∧ f a = i

lemma SplitAll.contact (bad : SplitAll H U T q) (hf : ExactOn H U q f)
    (hp : ProperOn H D g₂) (sub : U ∪ T ⊆ D) (dis : Disjoint U T)
    (bd : ∀ i ∈ D, degIn H D i ≤ 2) (ht : v ∈ T) {i j : Fin 2} (ne : i ≠ j) :
    ∃ A, Piece H U A ∧ tally A f i = tally A f j + 1 ∧
      ∃ a ∈ A, ∃ z ∈ U, z ∉ A ∧ f a = i ∧ f z = j ∧
        ∀ y ∈ U, H.Adj v y → y = a ∨ y = z := by
  obtain ⟨a,ha,ea,fa⟩ := bad f hf _ ht i
  obtain ⟨z,hz,ez,fz⟩ := bad f hf _ ht j
  have su : U ⊆ D := @fun _ h => sub (Finset.mem_union_left _ h)
  have vd := sub (Finset.mem_union_right _ ht)
  obtain ⟨A,h,aa⟩ := piece_at H ha
  have nz : z ∉ A := by
    intro za
    have eg : g₂ a = g₂ z := by
      exact (binary_alt (Ne.symm (hp _ vd _ (su ha) ea)) _).mpr (hp _ vd _ (su hz) ez)
    exact ne (fa.symm.trans ((h.same_color aa za (hp.mono su) hf.1 eg).trans fz))
  have na : v ∉ A := fun hv => Finset.disjoint_left.mp dis (h.sub hv) ht
  have le : degIn H A a ≤ 1 := by
    have ins : insert v A ⊆ D := insert_sub vd (h.sub.trans su)
    have hh := (subdeg (G := H) (v := a) ins).trans (bd _ (su ha))
    rw [plus_deg na ea.symm] at hh
    omega
  have shore := h.shore hf.1 (fun t ht' =>
    (subdeg (h.sub.trans su)).trans (bd _ (su (h.sub ht')))) aa le fa ne
  have cover := two_cover ((subdeg su).trans (bd _ vd)) ha ea hz ez (fun e => nz (e ▸ aa))
  refine ⟨A,h,?_,a,aa,z,hz,nz,fa,fz,cover⟩
  by_contra hn
  have bal : tally A f 0 = tally A f 1 := by
    have eq : tally A f i = tally A f j := by omega
    rcases binary_pair ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact eq
    exact eq.symm
  obtain ⟨y,hy,ey,fy⟩ := bad _ (flip_exact hf h.sub h.closed bal) _ ht i
  rcases cover _ hy ey with rfl | rfl
  · simp only [flip,aa,↓reduceIte,fa] at fy
    exact (show Fin.rev i ≠ i by
      rcases binary_cases i with rfl | rfl <;> decide) fy
  simp only [flip,nz,↓reduceIte,fz] at fy
  exact ne fy.symm

lemma orient_three (hf : ExactOn H U q f) (hp : ProperOn H D g₂)
    (sub : U ∪ T ⊆ D) (dis : Disjoint U T) (bd : ∀ i ∈ D, degIn H D i ≤ 2)
    (ct : T.card = 3) :
    ∃ (g : V → Fin 2) (t : V) (i : Fin 2), ExactOn H U q g ∧ t ∈ T ∧
      ∀ a ∈ U, H.Adj t a → g a ≠ i := by
  by_contra hn
  have bad : SplitAll H U T q := by
    intro g hg t ht i
    by_contra no
    exact hn ⟨g,t,i,hg,ht,fun a ha e he => no ⟨a,ha,e,he⟩⟩
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨A,ha,sz,_⟩ := bad.contact hf hp sub dis bd ht (show (0 : Fin 2) ≠ 1 by decide)
  have cap := ha.capacity dis sub bd
  have free : ∃ v ∈ T, Misses H A v := by
    by_contra no
    have le := Finset.sum_le_sum (s := T) (fun v hv =>
      show 1 ≤ degIn H A v from (meets_iff_degIn_pos ..).mp
        (byContradiction fun h => no ⟨v,hv,(not_meets_iff_misses ..).mp h⟩))
    rw [Finset.sum_const,smul_eq_mul,mul_one] at le
    omega
  obtain ⟨v,hv,miss⟩ := free
  obtain ⟨B,hb,sz',a,ab,z,_,nz,fa,fz,cover⟩ :=
    bad.contact hf hp sub dis bd hv (show (1 : Fin 2) ≠ 0 by decide)
  have hit : H.Adj v a := by
    obtain ⟨y,hy,e,fy⟩ := bad f hf _ hv 1
    rcases cover _ hy e with h | h
    · rwa [← h]
    rw [h,fz] at fy
    exact absurd fy (by decide)
  have nA : a ∉ A := fun h => miss _ h hit
  have hd := ha.separate hb ab nA
  have closed : ClosedIn H U (A ∪ B) := by
    intro i hi j hj e
    rcases Finset.mem_union.mp hi with h | h
    · exact Finset.mem_union_left _ (ha.closed _ h _ hj e)
    exact Finset.mem_union_right _ (hb.closed _ h _ hj e)
  have bal : tally (A ∪ B) f 0 = tally (A ∪ B) f 1 := by
    rw [tally_union hd,tally_union hd]; omega
  obtain ⟨y,hy,ey,fy⟩ := bad _ (flip_exact hf (Finset.union_subset ha.sub hb.sub) closed bal) _ hv 1
  rcases cover _ hy ey with eq | eq
  · have mem : a ∈ A ∪ B := Finset.mem_union_right _ ab
    rw [eq] at fy
    simp only [flip,mem,↓reduceIte,fa] at fy
    exact (show Fin.rev (1 : Fin 2) ≠ 1 by decide) fy
  have out : y ∉ A ∪ B := fun h => (Finset.mem_union.mp h).elim
    (fun h' => miss _ h' ey) (fun h' => nz (eq ▸ h'))
  rw [show flip (A ∪ B) f y = f y by simp [flip,out],eq,fz] at fy
  exact absurd fy (by decide)

end Two
end LocalCount

/-- With three independent solos, two can enter the target. First balance
the complement of all three. If a contact is split, a whole component
can be flipped, alone or paired with one having the opposite imbalance. -/
theorem b2_three_solos_balance {V : Type} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {r s q : ℕ} {D T : Finset V} {x : V}
    (m : IsMinCounterexample r s G) (sz : D.card = 2*q+1) (ho : OreOn H D 2)
    (hc : CleanOn H D 2) {f : V → Fin 2} (hf : ProperOn H D f) (nx : x ∉ D)
    (ht : N_in H D x = T) (ct : T.card = 3) (ind : Independent H T) :
    ∃ v ∈ T, ∃ w ∈ T, w ≠ v ∧ ¬ H.Adj w v ∧
      EquitablyColorableFin (H.induce (LocalCount.star D x v w : Set V)) 2 := by
  let U := D \ T
  have sub : T ⊆ D := @fun i hi => (mem_N_in.mp (ht.symm ▸ hi : i ∈ N_in H D x)).2
  have su : U ⊆ D := Finset.sdiff_subset
  have dis : Disjoint U T := Finset.disjoint_left.mpr @fun _ h => (Finset.mem_sdiff.mp h).2
  have card : U.card = 2*(q-1) := by
    have := Finset.card_sdiff_add_card_eq_card sub
    unfold U; omega
  obtain ⟨g,hg⟩ := exact_of_balance (by decide : 0 < 2) card
    (balance_sub m (by decide) m.hr ho hf hc su)
  obtain ⟨a,t,i,pa,tt,free⟩ := orient_three hg hf (Finset.union_subset su sub)
    dis (fun _ h => max_two ho hc h) ct
  have nt : t ∉ U := fun h => Finset.disjoint_left.mp dis h tt
  obtain ⟨h,ph,ft,ch⟩ := insert_color_spec pa.1 nt i
    (fun _ h => free _ (mem_N_in.mp h).2 (mem_N_in.mp h).1)
  let j := Fin.rev i
  have ji : j ≠ i := by
    unfold j
    rcases binary_cases i with rfl | rfl <;> decide
  have nu : x ∉ insert t U := fun h => nx (SingleClass.insert_sub (sub tt) su h)
  have fj : ∀ y ∈ N_in H (insert t U) x, h y ≠ j := by
    intro y hy
    obtain ⟨e,hy⟩ := mem_N_in.mp hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [ft]; exact Ne.symm ji
    exact ((Finset.mem_sdiff.mp hy).2 (ht ▸ mem_N_in.mpr ⟨e,su hy⟩)).elim
  obtain ⟨l,pl,cl⟩ := insert_color ph nu j fj
  have eq : ExactOn H (insert x (insert t U)) q l := by
    refine ⟨pl,fun z => ?_⟩
    rw [cl,ch,pa.2]
    have hq : q-1+1 = q := by have := Finset.card_le_card sub; omega
    rcases binary_cover (Ne.symm ji) z with hzi | hzj
    · subst z; simp [ji,hq]
    subst z; simp [Ne.symm ji,hq]
  have c2 : (T.erase t).card = 2 := by have := Finset.card_erase_add_one tt; omega
  obtain ⟨v,hv,w,hw,ne⟩ := SingleClass.pair_of_card c2.ge
  obtain ⟨vt,vt'⟩ := Finset.mem_erase.mp hv
  obtain ⟨wt,wt'⟩ := Finset.mem_erase.mp hw
  have cover : ({v,w} : Finset V) = T.erase t := Finset.eq_of_subset_of_card_le
    (SingleClass.insert_sub hv (Finset.singleton_subset_iff.mpr hw))
    (by rw [Finset.card_pair ne,c2])
  have seteq : (D.erase v).erase w = insert t U := by
    ext z
    by_cases zt : z = t
    · subst z; simp [Ne.symm wt,Ne.symm vt,sub tt]
    have he : (z = v ∨ z = w) ↔ z ∈ T := by
      have h : z ∈ ({v,w} : Finset V) ↔ z ∈ T.erase t := by rw [cover]
      simpa [zt] using h
    simp only [Finset.mem_erase,Finset.mem_insert,U,Finset.mem_sdiff,← he]
    constructor
    · rintro ⟨nw,nv,dz⟩
      exact Or.inr ⟨dz,fun h => h.elim nv nw⟩
    rintro (eq | ⟨dz,hn⟩)
    · exact (zt eq).elim
    exact ⟨fun h => hn (Or.inr h),fun h => hn (Or.inl h),dz⟩
  refine ⟨v,vt',w,wt',Ne.symm ne,ind _ wt' _ vt',?_⟩
  rw [LocalCount.star,seteq]; exact eq.balanced

namespace LocalCount
open SingleClass

variable {V : Type} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
  {r s b q : ℕ} {c : V → Fin r} {S I X : Fin r} {x v u w : V} {q_opt : Option V}
  {C D T R F : Finset V} {l : List (CliqueStep V)}

def singles (G : SimpleGraph V) [DecidableRel G.Adj] (C D : Finset V) :=
  D.filter (fun t => degIn G C t = 1)

def emptyCenters (G : SimpleGraph V) [DecidableRel G.Adj] (C D : Finset V) :=
  C.filter (fun x => degIn G (singles G C D) x = 0)

lemma single_at (hx : x ∈ C) :
    v ∈ N_in G (singles G C D) x ↔ v ∈ D ∧ N_in G C v = {x} := by
  rw [mem_N_in,singles,Finset.mem_filter]
  constructor
  · rintro ⟨e,hv,hd⟩
    exact ⟨hv,solo_of_le hx e.symm hd.le⟩
  rintro ⟨hv,hs⟩
  exact ⟨(solo_edge hs).symm,hv,by rw [degIn,hs,Finset.card_singleton]⟩

lemma Prefix.independent_two_avoid (p : Prefix G s 2 c S X l q C D H R)
    (k : Selected G s 2 c S I X q_opt)
    (endp : ExhaustedAvoid G H C D (marks G c S X) r 2 q_opt) (hx : x ∈ C)
    (hno_q : ∀ q₁, q_opt = some q₁ → q₁ ∉ N_in G D x)
    (reg : IsRegular G r x) (dx : degIn G D x = 3)
    (all : ∀ y ∈ N_in G D x, N_in G C y = {x}) :
    Independent H (N_in G D x) := by
  intro a ha z hz e
  have sub : ({a,z} : Finset V) ⊆ N_in G D x :=
    insert_sub ha (Finset.singleton_subset_iff.mpr hz)
  refine endp x {a,z} (fun q₁ hq hmem => hno_q q₁ hq (sub hmem))
    ⟨hx,p.unmarked k (mem_N_in.mp ha).2 (all _ ha),reg,dx,
    Finset.card_pair e.ne,@fun _ h => (mem_N_in.mp (sub h)).2,fun _ h => all _ (sub h),?_⟩
  intro i hi j hj ne
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (ne rfl).elim
  · exact e
  · exact e.symm
  exact (ne rfl).elim

lemma Prefix.all_three_avoid (p : Prefix G s 2 c S X l q C D H R)
    (k : Selected G s 2 c S I X q_opt)
    (endp : ExhaustedAvoid G H C D (marks G c S X) r 2 q_opt) (hx : x ∈ C)
    (hno_q : ∀ q₁, q_opt = some q₁ → q₁ ∉ N_in G D x)
    (reg : IsRegular G r x) (dx : degIn G D x = 3)
    (all : ∀ y ∈ N_in G D x, N_in G C y = {x}) : False := by
  have ind := p.independent_two_avoid k endp hx hno_q reg dx all
  have eq : N_in H D x = N_in G D x := by
    ext a; rw [mem_N_in,mem_N_in,p.same _ hx]
  obtain ⟨f,hf⟩ := p.proper
  obtain ⟨a,ha,z,hz,ne,na,bal⟩ := b2_three_solos_balance k.minimal p.cardD p.ore p.clean hf
    (Finset.disjoint_left.mp (p.disj k) hx) eq dx ind
  exact p.pair k hx (mem_N_in.mp ha).2 (mem_N_in.mp hz).2 ne na (all _ ha) (all _ hz) bal

omit [Fintype V] in
private lemma choose_subset (h : b ≤ T.card) : ∃ A ⊆ T, A.card = b := by
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let f : Fin b → V := fun i => (e ⟨i.val,lt_of_lt_of_le i.isLt h⟩).1
  have inj : Function.Injective f := by
    intro i j eq
    have he : (⟨i.val,lt_of_lt_of_le i.isLt h⟩ : Fin T.card) =
        ⟨j.val,lt_of_lt_of_le j.isLt h⟩ := e.injective (Subtype.ext eq)
    exact Fin.ext (Fin.mk.inj he)
  refine ⟨Finset.univ.image f,?_,by rw [Finset.card_image_of_injective _ inj,
    Finset.card_univ,Fintype.card_fin]⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact (e ⟨j.val,lt_of_lt_of_le j.isLt h⟩).2

lemma Prefix.few_avoid (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D)
    (endp : ExhaustedAvoid G H C D (marks G c S X) r b q_opt) (hx : x ∈ C)
    (hno_q : ∀ q₁, q_opt = some q₁ → N_in G C q₁ ≠ {x})
    (nm : x ∉ marks G c S X) (reg : IsRegular G r x) (dx : degIn G D x = b+1) :
    degIn G (singles G C D) x < b := by
  by_contra hn
  have ge : b ≤ (N_in G (singles G C D) x).card := le_of_not_gt hn
  obtain ⟨T,sub,ct⟩ := choose_subset ge
  have solos := fun i (hi : i ∈ T) => (single_at hx).mp (sub hi)
  have hT_avoid : ∀ q₁, q_opt = some q₁ → q₁ ∉ T := fun q₁ hq hmem =>
    hno_q q₁ hq (solos q₁ hmem).2
  have pair : ∃ v ∈ T, ∃ w ∈ T, w ≠ v ∧ ¬ H.Adj w v := by
    by_contra no
    exact endp x T hT_avoid ⟨hx,nm,reg,dx,ct,@fun _ hi => (solos _ hi).1,fun _ hi => (solos _ hi).2,
      fun a ha z hz ne => byContradiction fun h => no ⟨z,hz,a,ha,ne,h⟩⟩
  obtain ⟨v,tv,w,tw,ne,na⟩ := pair
  obtain ⟨hv,sv⟩ := solos v tv
  obtain ⟨hw,sw⟩ := solos w tw
  have hv_ne : ∀ q₁, q_opt = some q₁ → v ≠ q₁ := fun q₁ hq hEq => hT_avoid q₁ hq (hEq ▸ tv)
  apply p.pair k hx hv hw ne na sv sw
  refine p.star_balance k hq_in hv_ne hx reg dx hv hw ne sv sw ?_
  intro a ha sa
  by_contra hnot
  have lt : ¬ 3 ≤ b := fun h => hnot (Or.inl h)
  have eq : b = 2 := by have := k.two; omega
  subst eq
  obtain ⟨aw,h⟩ := Finset.mem_erase.mp ha
  obtain ⟨av,ad⟩ := Finset.mem_erase.mp h
  have all : ∀ y ∈ N_in G D x, N_in G C y = {x} := by
    have va := mem_N_in.mpr ⟨(solo_edge sv).symm,hv⟩
    have wa := mem_N_in.mpr ⟨(solo_edge sw).symm,hw⟩
    have aa := mem_N_in.mpr ⟨(solo_edge sa).symm,ad⟩
    have hsub : ({a,w,v} : Finset V) ⊆ N_in G D x :=
      insert_sub aa (insert_sub wa (Finset.singleton_subset_iff.mpr va))
    have he : ({a,w,v} : Finset V) = N_in G D x := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_insert_of_notMem (show a ∉ ({w,v} : Finset V) by simp [aw,av]),
        Finset.card_pair ne]
      exact dx.le
    rw [← he]
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact sa
    · exact sw
    exact sv
  exact p.all_three_avoid k endp hx (fun q₁ hq hmem => hno_q q₁ hq (all q₁ hmem)) reg dx all

lemma Prefix.few_with_q (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X (some u))
    (huD : u ∈ D)
    (endp : ExhaustedAvoid G H C D (marks G c S X) r b (some u)) (hx : x ∈ C)
    (hu_solo : N_in G C u = {x})
    (nm : x ∉ marks G c S X) (reg : IsRegular G r x) (dx : degIn G D x = b+1) :
    degIn G (singles G C D) x ≤ b := by
  by_contra hn
  have hu_mem : u ∈ N_in G (singles G C D) x := (single_at hx).mpr ⟨huD, hu_solo⟩
  have hge : b ≤ ((N_in G (singles G C D) x).erase u).card := by
    have h1 := Finset.card_erase_add_one hu_mem
    unfold degIn at hn; omega
  obtain ⟨T, sub, ct⟩ := choose_subset hge
  have solos := fun i (hi : i ∈ T) => (single_at hx).mp (Finset.mem_erase.mp (sub hi)).2
  have hT_avoid : ∀ q₁, some u = some q₁ → q₁ ∉ T := fun q₁ hq hmem => by
    cases hq; exact (Finset.mem_erase.mp (sub hmem)).1 rfl
  have pair : ∃ v ∈ T, ∃ w ∈ T, w ≠ v ∧ ¬ H.Adj w v := by
    by_contra no
    exact endp x T hT_avoid ⟨hx,nm,reg,dx,ct,@fun _ hi => (solos _ hi).1,fun _ hi => (solos _ hi).2,
      fun a ha z hz ne => byContradiction fun h => no ⟨z,hz,a,ha,ne,h⟩⟩
  obtain ⟨v, tv, w, tw, ne, na⟩ := pair
  obtain ⟨hv, sv⟩ := solos v tv
  obtain ⟨hw, sw⟩ := solos w tw
  have hq_in : ∀ q₁, some u = some q₁ → q₁ ∈ D := fun q₁ hq => by cases hq; exact huD
  have hv_ne : ∀ q₁, some u = some q₁ → v ≠ q₁ := fun q₁ hq hEq => hT_avoid q₁ hq (hEq ▸ tv)
  have hw_ne : ∀ q₁, some u = some q₁ → w ≠ q₁ := fun q₁ hq hEq => hT_avoid q₁ hq (hEq ▸ tw)
  by_cases hb3 : 3 ≤ b
  · exact p.pair k hx hv hw ne na sv sw
      (p.star_balance k hq_in hv_ne hx reg dx hv hw ne sv sw (fun _ _ _ => Or.inl hb3))
  · have hb2 : b = 2 := by have := k.two; omega
    subst hb2
    have huv_ne : u ≠ v := (hv_ne u rfl).symm
    have huw_ne : u ≠ w := (hw_ne u rfl).symm
    have hN_eq : ({u, w, v} : Finset V) = N_in G D x := by
      have va := mem_N_in.mpr ⟨(solo_edge sv).symm, hv⟩
      have wa := mem_N_in.mpr ⟨(solo_edge sw).symm, hw⟩
      have ua := mem_N_in.mpr ⟨(solo_edge hu_solo).symm, huD⟩
      have hsub : ({u, w, v} : Finset V) ⊆ N_in G D x :=
        insert_sub ua (insert_sub wa (Finset.singleton_subset_iff.mpr va))
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_insert_of_notMem (show u ∉ ({w, v} : Finset V) by simp [huw_ne, huv_ne]),
        Finset.card_pair ne]
      exact dx.le
    by_cases huv : H.Adj u v
    · refine p.pair k hx hv hw ne na sv sw
        (p.star_balance k hq_in hv_ne hx reg dx hv hw ne sv sw (fun a ha sa => Or.inr ?_))
      have ha_N : a ∈ N_in G D x := mem_N_in.mpr ⟨(solo_edge sa).symm, (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2⟩
      rw [← hN_eq] at ha_N
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_N
      rcases ha_N with rfl | h1 | h2
      · exact huv
      · exact False.elim ((Finset.mem_erase.mp ha).1 h1)
      · exact False.elim ((Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 h2)
    · by_cases huw : H.Adj u w
      · refine p.pair k hx hw hv ne.symm (fun e => na e.symm) sw sv
          (p.star_balance k hq_in hw_ne hx reg dx hw hv ne.symm sw sv (fun a ha sa => Or.inr ?_))
        have ha_N : a ∈ N_in G D x := mem_N_in.mpr ⟨(solo_edge sa).symm, (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2⟩
        rw [← hN_eq] at ha_N
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_N
        rcases ha_N with rfl | h1 | h2
        · exact huw
        · exact False.elim ((Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 h1)
        · exact False.elim ((Finset.mem_erase.mp ha).1 h2)
      · have ind : Independent H (N_in G D x) := by
          rw [← hN_eq]
          intro a ha z hz e
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hz
          rcases ha with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
          · exact e.ne rfl
          · exact huw e
          · exact huv e
          · exact huw e.symm
          · exact e.ne rfl
          · exact na e
          · exact huv e.symm
          · exact na e.symm
          · exact e.ne rfl
        have eq : N_in H D x = N_in G D x := by
          ext a; rw [mem_N_in, mem_N_in, p.same _ hx]
        obtain ⟨f, hf⟩ := p.proper
        obtain ⟨a, ha, z, hz, ne', na', bal⟩ := b2_three_solos_balance k.minimal p.cardD p.ore p.clean hf
          (Finset.disjoint_left.mp (p.disj k) hx) eq dx ind
        have all : ∀ y ∈ N_in G D x, N_in G C y = {x} := by
          rw [← hN_eq]; intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact hu_solo
          · exact sw
          · exact sv
        exact p.pair k hx (mem_N_in.mp ha).2 (mem_N_in.mp hz).2 ne' na' (all _ ha) (all _ hz) bal

lemma Prefix.recipient_avoid (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D)
    (hx : x ∈ C \ emptyCenters G C D)
    (hno_q : ∀ q₁, q_opt = some q₁ → N_in G C q₁ ≠ {x}) :
    x ∉ marks G c S X ∧ ¬ IsLarge G r x ∧ degIn G D x ≤ b+1 := by
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  have pos : 0 < degIn G (singles G C D) x :=
    Nat.pos_of_ne_zero (fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩))
  obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
  obtain ⟨hv,sv⟩ := (single_at hx).mp hv
  have hv_ne : ∀ q₁, q_opt = some q₁ → v ≠ q₁ := fun q₁ hq hEq => hno_q q₁ hq (hEq ▸ sv)
  have nm := p.unmarked k hv sv
  have nl := p.no_large k hq_in hv_ne hx hv sv
  have bd := center_bound k.target.mem_acc (p.centers hx) nm
  rw [k.count,← p.degree _ hx] at bd
  refine ⟨nm,nl,?_⟩
  rw [← epsInt_pos_iff] at nl
  omega

lemma Prefix.weight_avoid (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X q_opt)
    (hq_in : ∀ q₁, q_opt = some q₁ → q₁ ∈ D)
    (endp : ExhaustedAvoid G H C D (marks G c S X) r b q_opt)
    (hx : x ∈ C \ emptyCenters G C D)
    (hno_q : ∀ q₁, q_opt = some q₁ → N_in G C q₁ ≠ {x}) :
    degIn G D x + degIn G (singles G C D) x ≤ 2*b := by
  obtain ⟨nm,nl,bd⟩ := p.recipient_avoid k hq_in hx hno_q
  have hc := (Finset.mem_sdiff.mp hx).1
  by_cases sm : degIn G D x ≤ b
  · have le : degIn G (singles G C D) x ≤ degIn G D x := subdeg (Finset.filter_subset _ _)
    omega
  have reg := center_bound k.target.mem_acc (p.centers hc) nm
  rw [k.count,← p.degree _ hc] at reg
  rw [← epsInt_pos_iff] at nl
  have := p.few_avoid k hq_in endp hc hno_q nm (epsInt_eq_zero_iff.mp (by omega)) (by omega)
  omega

lemma Prefix.recipient (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X none)
    (hx : x ∈ C \ emptyCenters G C D) :
    x ∉ marks G c S X ∧ ¬ IsLarge G r x ∧ degIn G D x ≤ b+1 :=
  p.recipient_avoid k (fun _ h => by simp at h) hx (fun _ h => by simp at h)

lemma Prefix.weight (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X none)
    (endp : Exhausted G H C D (marks G c S X) r b)
    (hx : x ∈ C \ emptyCenters G C D) :
    degIn G D x + degIn G (singles G C D) x ≤ 2*b :=
  p.weight_avoid k (fun _ h => by simp at h) (fun x T _ => endp x T) hx (fun _ h => by simp at h)

lemma Prefix.count (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X none)
    (endp : Exhausted G H C D (marks G c S X) r b) :
    2 + 2*b*q ≤ 2*b*(C \ emptyCenters G C D).card +
      ∑ x ∈ emptyCenters G C D, degIn G (Bset G c S) x := by
  let A := singles G C D
  let F := emptyCenters G C D
  let wt := fun x => degIn G D x + degIn G A x
  have asub : A ⊆ D := Finset.filter_subset _ _
  have fs : F ⊆ C := Finset.filter_subset _ _
  have lower : 2 + 2*b*q ≤ ∑ x ∈ C, wt x := by
    unfold wt
    rw [Finset.sum_add_distrib,count_edges G D C,count_edges G A C,← Finset.sum_sdiff asub]
    have one : ∑ i ∈ A, degIn G C i = A.card := by
      calc
        _ = ∑ _i ∈ A, 1 := Finset.sum_congr rfl fun _ hi => (Finset.mem_filter.mp hi).2
        _ = _ := by simp
    have two : ∀ i ∈ D \ A, 2 ≤ degIn G C i := by
      intro i hi
      obtain ⟨hd,hn⟩ := Finset.mem_sdiff.mp hi
      have pos : 0 < degIn G C i := Finset.card_pos.mpr (p.contact k hd)
      have ne : degIn G C i ≠ 1 := fun h => hn (Finset.mem_filter.mpr ⟨hd,h⟩)
      omega
    have le := Finset.sum_le_sum two
    rw [Finset.sum_const,smul_eq_mul] at le
    have := Finset.card_sdiff_add_card_eq_card asub
    have := p.cardD
    rw [one,Nat.mul_assoc]; omega
  have upper : ∑ x ∈ C \ F, wt x ≤ 2*b*(C \ F).card := by
    have le := Finset.sum_le_sum (s := C \ F) (fun _ hx => p.weight k endp hx)
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm] at le
    exact le
  have exactF : ∑ x ∈ F, wt x = ∑ x ∈ F, degIn G (Bset G c S) x := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hc,hz⟩ := Finset.mem_filter.mp hi
    change degIn G D i + degIn G (singles G C D) i = _
    rw [hz,add_zero,p.degree i hc]
  rw [← Finset.sum_sdiff fs,exactF] at lower
  exact lower.trans (Nat.add_le_add upper le_rfl)

lemma Prefix.full (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X none)
    (endp : Exhausted G H C D (marks G c S X) r b) : X ≠ S := by
  intro eq
  have no : ∀ i ∈ colorClass c X, i ∉ marks G c S X := by
    intro i hi hm
    obtain ⟨j,hj,_⟩ := (mark_iff k.target.mem_acc (memC.mp hi)).mp hm
    have := Finset.card_erase_add_one k.target.mem_acc
    have := Finset.card_pos.mpr ⟨j,hj⟩
    rcases k.target with ⟨cnt,_⟩ | ht
    · unfold accCount at cnt; omega
    exact ht.2.2.1 eq
  let F := emptyCenters G C D
  have fs : F ⊆ C := Finset.filter_subset _ _
  have le := Finset.sum_le_sum (s := F)
    (fun i hi => k.bound (p.centers (fs hi)) (no _ (p.centers (fs hi))))
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm] at le
  have sz : (C \ F).card + F.card + 1 = q := by
    rw [Finset.card_sdiff_add_card_eq_card fs]
    have h := p.cardC
    rw [eq] at h
    have := k.maximum.1.2.2.1
    omega
  have h := p.count k endp
  have he : 2*b*((C \ F).card + F.card + 1) = 2*b*q := congrArg (fun n => 2*b*n) sz
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at he
  change 2 + 2*b*q ≤ 2*b*(C \ F).card + ∑ i ∈ F, degIn G (Bset G c S) i at h
  omega

lemma Prefix.surplus (p : Prefix G s b c S X l q C D H R) (k : Selected G s b c S I X none)
    (endp : Exhausted G H C D (marks G c S X) r b) :
    2 + 2*b*(emptyCenters G C D).card ≤ ∑ i ∈ emptyCenters G C D, degIn G (Bset G c S) i := by
  have xi : X ≠ I := fun h => (Finset.mem_sdiff.mp
    (surplus_mem_inaccClasses k.maximum.1 k.minimal.hfail)).2 (h ▸ k.target.mem_acc)
  have sz := p.cardC
  rw [k.maximum.1.2.2.2.2 X (p.full k endp) xi] at sz
  have ce : C.card = q := by omega
  have he := Finset.card_sdiff_add_card_eq_card (show emptyCenters G C D ⊆ C from
    Finset.filter_subset _ _)
  have h := p.count k endp
  rw [← ce,← he,Nat.mul_add] at h
  omega

omit [Fintype V] in
lemma surplus_cast {d : V → ℕ} (h : 2 + 2*b*F.card ≤ ∑ i ∈ F, d i) :
    (2 : ℤ) ≤ ∑ i ∈ F, ((d i : ℤ) - 2 * (b : ℤ)) := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have he : (2 : ℤ) + 2 * (b : ℤ) * (F.card : ℤ) ≤ ((∑ i ∈ F, d i : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at he
  rw [mul_comm (F.card : ℤ)]
  omega

omit [Fintype V] in
lemma surplus_cast_one {d : V → ℕ} (h : 1 + 2*b*F.card ≤ ∑ i ∈ F, d i) :
    (1 : ℤ) ≤ ∑ i ∈ F, ((d i : ℤ) - 2 * (b : ℤ)) := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have he : (1 : ℤ) + 2 * (b : ℤ) * (F.card : ℤ) ≤ ((∑ i ∈ F, d i : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at he
  rw [mul_comm (F.card : ℤ)]
  omega

end LocalCount

/-- Core reduction trace and active-site invariants used by Section 9–11 replay and comparison
engines (shared between standard surplus `≥ 2` and single-vertex-avoidance surplus `≥ 1`). -/
structure ReductionData {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (s : ℕ) (c : V → Fin r) (iS X : Fin r) where
  steps : List (CliqueStep V)
  q : ℕ
  C_fin : Finset V
  D_fin : Finset V
  H_fin : SimpleGraph V
  dec_fin : DecidableRel H_fin.Adj
  recorded : Finset V
  F : Finset V
  hprefix :
    letI : DecidableRel H_fin.Adj := dec_fin
    Prefix G s (inaccCount G c iS) c iS X steps q C_fin D_fin H_fin recorded
  hsteps_props : Trace G r (inaccCount G c iS) (marks G c iS X) (colorClass c X)
    (Bset G c iS) steps C_fin D_fin H_fin recorded
  hEmpty_sub_F : emptyCenters G C_fin D_fin ⊆ F
  hF_sub : F ⊆ C_fin
  hF_X : F ⊆ colorClass c X
  hM_sub_F : (colorClass c X).filter (IsMovable G c iS) ⊆ F
  hge_b2_mem_F : ∀ x ∈ colorClass c X, inaccCount G c iS + 2 ≤ degIn G (Bset G c iS) x → x ∈ F
  hF_unmarked_deg_le : ∀ x ∈ F, ¬ IsMovable G c iS x →
    degIn G (Bset G c iS) x ≤ 2 * inaccCount G c iS
  hC_sdiff_F : ∀ x ∈ C_fin \ F, ¬ IsMovable G c iS x ∧ ¬ IsLarge G r x ∧
    degIn G (Bset G c iS) x ≤ inaccCount G c iS + 1
  hcontact : ∀ v ∈ D_fin, (N_in G C_fin v).Nonempty

/-- The complete reduction, with its chronological trace. H_fin restricted
to D_fin is the final payer graph. All degrees in the two surplus formulas
are taken in the original graph and original payer set. -/
structure ExhaustiveReduction {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (s : ℕ) (c : V → Fin r) (iS X : Fin r) extends ReductionData G s c iS X where
  hexhausted : Exhausted G H_fin C_fin D_fin (marks G c iS X) r (inaccCount G c iS)
  hF : F = emptyCenters G C_fin D_fin
  hsurplus_nat : 2 + 2 * inaccCount G c iS * F.card ≤ ∑ x ∈ F, degIn G (Bset G c iS) x
  hsurplus_int : (2 : ℤ) ≤ ∑ x ∈ F, ((degIn G (Bset G c iS) x : ℤ) -
    2 * (inaccCount G c iS : ℤ))

section Conclusions
open SingleClass

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {r s : ℕ} {c : V → Fin r} {iS iL X : Fin r}

/-- Lemma 7.1. Apply to the first two optimality clauses and the final
two conclusions of the clean minimizer theorem. -/
theorem exists_exhaustive_reduction (hmin : IsMinCounterexample r s G)
    {P : (V → Fin r) → Fin r → Prop} (hfam : CleanFamily G r s iS X P)
    (hb2 : 2 ≤ inaccCount G c iS) (f : V → ℕ → ℚ) (hf : IsCostFn (inaccCount G c iS) f)
    (hP : P c iL)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c iS X ≤ Phi G f c' iS X)
    (hmax_lg : ∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
      largePayerCount G r c' iS ≤ largePayerCount G r c iS)
    (hclean : IsClean G c iS)
    (hno_lg : ∀ v ∈ Bset G c iS, ∀ x ∈ colorClass c X,
      N_in G (colorClass c X) v = {x} → ¬ IsLarge G r x) :
    X ≠ iS ∧ Nonempty (ExhaustiveReduction G s c iS X) := by
  have k := selected_of_min hmin hfam hP hb2 hf hmin_phi hmax_lg hclean hno_lg
  obtain ⟨l,q,C,D,R,H,d,p,stop⟩ := k.initial.exhaust k
  let _ : DecidableRel H.Adj := d
  let F := emptyCenters G C D
  have sub : F ⊆ C := Finset.filter_subset _ _
  have bound := p.surplus k stop
  refine ⟨p.full k stop,⟨{
    steps := l, q := q, C_fin := C, D_fin := D, H_fin := H, dec_fin := d, recorded := R, F := F,
    hprefix := p, hsteps_props := p.trace, hEmpty_sub_F := Finset.Subset.refl _,
    hF_sub := sub, hF_X := sub.trans p.centers,
    hM_sub_F := fun x hx => by
      by_contra hn
      exact (p.recipient k (Finset.mem_sdiff.mpr ⟨p.kept hx,hn⟩)).1 hx,
    hge_b2_mem_F := fun x hx ge => by
      have hc := p.high _ hx ge
      by_contra hn
      have le := (p.recipient k (Finset.mem_sdiff.mpr ⟨hc,hn⟩)).2.2
      rw [p.degree _ hc] at le; omega,
    hF_unmarked_deg_le := fun x hx nm => k.bound (p.centers (sub hx)) (fun h => nm (memM.mp h).2),
    hC_sdiff_F := fun x hx => by
      obtain ⟨nm,nl,le⟩ := p.recipient k hx
      have hc := (Finset.mem_sdiff.mp hx).1
      rw [p.degree _ hc] at le
      exact ⟨fun h => nm (Finset.mem_filter.mpr ⟨p.centers hc,h⟩),nl,le⟩,
    hcontact := fun _ h => p.contact k h,
    hexhausted := stop, hF := rfl, hsurplus_nat := bound, hsurplus_int := surplus_cast bound }⟩⟩

/-- Avoid-one variant of Lemma 7.1 for a `CleanFamilyAvoid G r s iS X (some v_f) P` where
`v_f` has at most one neighbor `q₁` in `Bset G c iS`: yields a `ReductionData` preserving all
Section 9 replay invariants with surplus `≥ 1`! -/
theorem exists_exhaustive_reduction_avoid_one (hmin : IsMinCounterexample r s G)
    {v_f q₁ : V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X (some v_f) P)
    (hXS : X ≠ iS)
    (hb2 : 2 ≤ inaccCount G c iS) (f : V → ℕ → ℚ) (hf : IsCostFn (inaccCount G c iS) f)
    (hP : P c iL)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c iS X ≤ Phi G f c' iS X)
    (hmax_lg : ∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
      largePayerCount G r c' iS ≤ largePayerCount G r c iS)
    (hclean : IsClean G c iS)
    (hno_lg : ∀ v ∈ Bset G c iS, ¬ G.Adj v v_f → ∀ x ∈ colorClass c X,
      N_in G (colorClass c X) v = {x} → ¬ IsLarge G r x)
    (hq₁_B : q₁ ∈ Bset G c iS)
    (hq₁_only : ∀ p ∈ Bset G c iS, G.Adj p v_f → p = q₁) :
    ∃ red : ReductionData G s c iS X,
      (1 : ℤ) ≤ ∑ x ∈ red.F, ((degIn G (Bset G c iS) x : ℤ) - 2 * (inaccCount G c iS : ℤ)) := by
  let b := inaccCount G c iS
  have k : Selected G s b c iS iL X (some q₁) :=
    selected_of_min_avoid hmin hfam hP hb2 hf hmin_phi hmax_lg hclean
      (fun p hp hna => hno_lg p hp (hna v_f rfl))
      (fun v' hv' p hp hadj => by cases hv'; exact ⟨q₁, rfl, hq₁_only p hp hadj⟩)
  obtain ⟨l, q, C, D, R, H, d, p, stop, hq₁_D_all⟩ :=
    k.initial.exhaust_avoid k (fun q' hq => by cases hq; exact hq₁_B)
  let _ : DecidableRel H.Adj := d
  have hq₁_D : q₁ ∈ D := hq₁_D_all q₁ rfl
  let A := singles G C D
  let E := emptyCenters G C D
  let Extra := C.filter (fun x => N_in G C q₁ = {x} ∧
    (x ∈ marks G c iS X ∨ IsLarge G r x ∨ b + 2 ≤ degIn G D x))
  let F := E ∪ Extra
  have hE_sub_F : E ⊆ F := Finset.subset_union_left
  have hF_sub_C : F ⊆ C := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  -- Every `x ∈ Extra \ E` has `q₁` as its UNIQUE solo (`degIn G A x = 1`)!
  have hExtra_degA : ∀ x ∈ Extra \ E, degIn G A x = 1 := by
    intro x hx
    obtain ⟨hxEx, _⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxC, hq_solo, hcond⟩ := Finset.mem_filter.mp hxEx
    have hq_mem : q₁ ∈ N_in G A x := (single_at hxC).mpr ⟨hq₁_D, hq_solo⟩
    have heq : N_in G A x = {q₁} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hq_mem, fun v hv => ?_⟩
      by_contra hne
      obtain ⟨hvD, hv_solo⟩ := (single_at hxC).mp hv
      have hv_ne : ∀ q', some q₁ = some q' → v ≠ q' := fun q' hq => by cases hq; exact hne
      have hnm : x ∉ marks G c iS X := p.unmarked k hvD hv_solo
      have hnl : ¬ IsLarge G r x := p.no_large k hq₁_D_all hv_ne hxC hvD hv_solo
      have hbd := center_bound k.target.mem_acc (p.centers hxC) hnm
      rw [k.count, ← p.degree _ hxC] at hbd
      rw [← epsInt_pos_iff] at hnl
      rcases hcond with h1 | h2 | h3
      · exact hnm h1
      · exact hnl (epsInt_pos_iff.mpr h2)
      · omega
    unfold degIn; rw [heq, Finset.card_singleton]
  -- Every `x ∈ C \ F` satisfies `¬ IsMovable ∧ ¬ IsLarge ∧ degIn G B x ≤ b + 1`!
  have hC_sdiff_F : ∀ x ∈ C \ F, ¬ IsMovable G c iS x ∧ ¬ IsLarge G r x ∧ degIn G (Bset G c iS) x ≤ b + 1 := by
    intro x hx
    obtain ⟨hxC, hx_notF⟩ := Finset.mem_sdiff.mp hx
    have hx_notE : x ∉ E := fun h => hx_notF (hE_sub_F h)
    by_cases hq_eq : N_in G C q₁ = {x}
    · have hnot_cond : ¬ (x ∈ marks G c iS X ∨ IsLarge G r x ∨ b + 2 ≤ degIn G D x) :=
        fun h => hx_notF (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxC, hq_eq, h⟩))
      push Not at hnot_cond
      rw [← p.degree _ hxC]
      exact ⟨fun hmv => hnot_cond.1 (Finset.mem_filter.mpr ⟨p.centers hxC, hmv⟩), hnot_cond.2.1, by omega⟩
    · obtain ⟨hnm, hnl, hle⟩ := p.recipient_avoid k hq₁_D_all (Finset.mem_sdiff.mpr ⟨hxC, hx_notE⟩)
        (fun q' hq => by cases hq; exact hq_eq)
      rw [p.degree _ hxC] at hle
      exact ⟨fun hmv => hnm (Finset.mem_filter.mpr ⟨p.centers hxC, hmv⟩), hnl, hle⟩
  -- Compute surplus `1 + 2 * b * F.card ≤ ∑ x ∈ F, degIn G B x`!
  have hsurp_nat : 1 + 2 * b * F.card ≤ ∑ x ∈ F, degIn G (Bset G c iS) x := by
    let wt := fun x => degIn G D x + degIn G A x
    have asub : A ⊆ D := Finset.filter_subset _ _
    have hlower : 2 + 2 * b * q ≤ ∑ x ∈ C, wt x := by
      unfold wt
      rw [Finset.sum_add_distrib, count_edges G D C, count_edges G A C, ← Finset.sum_sdiff asub]
      have one : ∑ i ∈ A, degIn G C i = A.card := by
        calc _ = ∑ _i ∈ A, 1 := Finset.sum_congr rfl fun _ hi => (Finset.mem_filter.mp hi).2
          _ = _ := by simp
      have two : ∀ i ∈ D \ A, 2 ≤ degIn G C i := by
        intro i hi
        obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp hi
        have pos : 0 < degIn G C i := Finset.card_pos.mpr (p.contact k hd)
        have ne : degIn G C i ≠ 1 := fun h => hn (Finset.mem_filter.mpr ⟨hd, h⟩)
        omega
      have le := Finset.sum_le_sum two
      rw [Finset.sum_const, smul_eq_mul] at le
      have := Finset.card_sdiff_add_card_eq_card asub
      have := p.cardD
      rw [one, Nat.mul_assoc]; omega
    -- At most one `x ∈ C` satisfies `N_in G C q₁ = {x}`!
    have hwt_F : ∑ x ∈ F, wt x ≤ (∑ x ∈ F, degIn G (Bset G c iS) x) + (if (Extra \ E).Nonempty then 1 else 0) := by
      have hcard_ex : (Extra \ E).card ≤ if (Extra \ E).Nonempty then 1 else 0 := by
        by_cases hne : (Extra \ E).Nonempty
        · simp only [hne, ↓reduceIte]
          refine Finset.card_le_one.mpr (fun x₁ hx₁ x₂ hx₂ => ?_)
          have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₁).1).2.1
          have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₂).1).2.1
          exact Finset.singleton_injective (h1.symm.trans h2)
        · have hemp : Extra \ E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          simp [hemp]
      have hsum_F : ∑ x ∈ F, wt x = (∑ x ∈ F, degIn G (Bset G c iS) x) + (Extra \ E).card := by
        have hF_split : F = E ∪ (Extra \ E) := by ext z; simp only [F, Finset.mem_union, Finset.mem_sdiff]; tauto
        have hdisj_FE : Disjoint E (Extra \ E) := Finset.disjoint_left.mpr (fun _ hz h => (Finset.mem_sdiff.mp h).2 hz)
        rw [hF_split, Finset.sum_union hdisj_FE, Finset.sum_union hdisj_FE]
        have hE_eq : ∑ x ∈ E, wt x = ∑ x ∈ E, degIn G (Bset G c iS) x :=
          Finset.sum_congr rfl (fun x hx => by
            obtain ⟨hxC, hz⟩ := Finset.mem_filter.mp hx
            change degIn G D x + degIn G A x = _
            rw [hz, add_zero, p.degree x hxC])
        have hEx_eq : ∑ x ∈ Extra \ E, wt x = (∑ x ∈ Extra \ E, degIn G (Bset G c iS) x) + (Extra \ E).card := by
          have h1 : ∑ x ∈ Extra \ E, wt x = ∑ x ∈ Extra \ E, (degIn G (Bset G c iS) x + 1) :=
            Finset.sum_congr rfl (fun x hx => by
              change degIn G D x + degIn G A x = _
              rw [p.degree x (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1, hExtra_degA x hx])
          rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hE_eq, hEx_eq]; omega
      omega
    have hwt_CF : ∑ x ∈ C \ F, wt x ≤ 2 * b * (C \ F).card + (if (Extra \ E).Nonempty then 0 else 1) := by
      -- For every `x ∈ C \ F` with `N_in G C q₁ ≠ {x}`, `wt x ≤ 2 * b`; for the at-most-one `x ∈ C \ F`
      -- with `N_in G C q₁ = {x}` (which can ONLY exist when `Extra \ E = ∅`!), `wt x ≤ 2 * b + 1`!
      let Bad := (C \ F).filter (fun x => N_in G C q₁ = {x})
      have hBad_sub : Bad ⊆ C \ F := Finset.filter_subset _ _
      have hBad_card : Bad.card ≤ if (Extra \ E).Nonempty then 0 else 1 := by
        by_cases hne : (Extra \ E).Nonempty
        · simp only [hne, ↓reduceIte]
          rcases hne with ⟨x₀, hx₀⟩
          have hx₀_Ex : x₀ ∈ Extra := (Finset.mem_sdiff.mp hx₀).1
          have hx₀_q : N_in G C q₁ = {x₀} := (Finset.mem_filter.mp hx₀_Ex).2.1
          have hemp : Bad = ∅ := by
            ext x; simp only [Bad, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hxCF hxq
            have hx_eq : x = x₀ := Finset.singleton_injective (hxq.symm.trans hx₀_q)
            exact (Finset.mem_sdiff.mp hxCF).2 (Finset.mem_union_right _ (hx_eq ▸ hx₀_Ex))
          rw [hemp, Finset.card_empty]
        · simp only [hne, ↓reduceIte]
          refine Finset.card_le_one.mpr (fun x₁ hx₁ x₂ hx₂ => ?_)
          exact Finset.singleton_injective
            ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
      have hwt_good : ∀ x ∈ (C \ F) \ Bad, wt x ≤ 2 * b := by
        intro x hx
        obtain ⟨hxCF, hxNotB⟩ := Finset.mem_sdiff.mp hx
        have hxq_ne : N_in G C q₁ ≠ {x} := fun h => hxNotB (Finset.mem_filter.mpr ⟨hxCF, h⟩)
        have hxCE : x ∈ C \ E := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxCF).1,
          fun h => (Finset.mem_sdiff.mp hxCF).2 (hE_sub_F h)⟩
        exact p.weight_avoid k hq₁_D_all stop hxCE (fun q' hq => by cases hq; exact hxq_ne)
      have hwt_bad : ∀ x ∈ Bad, wt x ≤ 2 * b + 1 := by
        intro x hx
        obtain ⟨hxCF, hxq⟩ := Finset.mem_filter.mp hx
        have hxC : x ∈ C := (Finset.mem_sdiff.mp hxCF).1
        obtain ⟨hnm_mv, hnl, hdegB⟩ := hC_sdiff_F x hxCF
        have hnm : x ∉ marks G c iS X := fun h => hnm_mv (memM.mp h).2
        rw [← p.degree _ hxC] at hdegB
        by_cases hsm : degIn G D x ≤ b
        · have hle : degIn G A x ≤ degIn G D x := subdeg (Finset.filter_subset _ _)
          show degIn G D x + degIn G A x ≤ 2 * b + 1; omega
        · have hreg := center_bound k.target.mem_acc (p.centers hxC) hnm
          rw [k.count, ← p.degree _ hxC] at hreg
          rw [← epsInt_pos_iff] at hnl
          have hfew := p.few_with_q k hq₁_D stop hxC hxq hnm (epsInt_eq_zero_iff.mp (by omega)) (by omega)
          change degIn G A x ≤ b at hfew
          show degIn G D x + degIn G A x ≤ 2 * b + 1; omega
      rw [← Finset.sum_sdiff hBad_sub]
      have h1 := Finset.sum_le_sum hwt_good
      have h2 := Finset.sum_le_sum hwt_bad
      rw [Finset.sum_const, smul_eq_mul] at h1 h2
      have hcard := Finset.card_sdiff_add_card_eq_card hBad_sub
      have hmul : ((C \ F) \ Bad).card * (2 * b) + Bad.card * (2 * b + 1) =
          2 * b * (C \ F).card + Bad.card := by
        have hsum_card : ((C \ F) \ Bad).card * (2 * b) + Bad.card * (2 * b) = (C \ F).card * (2 * b) := by
          rw [← Nat.add_mul, hcard]
        rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, hsum_card, Nat.mul_comm]
      omega
    have hcomb : 2 + 2 * b * q ≤ 2 * b * (C \ F).card + (∑ x ∈ F, degIn G (Bset G c iS) x) + 1 := by
      rw [← Finset.sum_sdiff hF_sub_C] at hlower
      split_ifs at hwt_F hwt_CF <;> omega
    have hxi : X ≠ iL := fun h => (Finset.mem_sdiff.mp
      (surplus_mem_inaccClasses k.maximum.1 k.minimal.hfail)).2 (h ▸ k.target.mem_acc)
    have hsz := p.cardC
    rw [k.maximum.1.2.2.2.2 X hXS hxi] at hsz
    have hce : C.card = q := by omega
    have hhe := Finset.card_sdiff_add_card_eq_card hF_sub_C
    rw [← hce, ← hhe, Nat.mul_add] at hcomb
    omega
  refine ⟨{
    steps := l, q := q, C_fin := C, D_fin := D, H_fin := H, dec_fin := d, recorded := R, F := F,
    hprefix := p, hsteps_props := p.trace, hEmpty_sub_F := hE_sub_F,
    hF_sub := hF_sub_C, hF_X := hF_sub_C.trans p.centers,
    hM_sub_F := fun x hx => by
      by_contra hn
      exact (hC_sdiff_F x (Finset.mem_sdiff.mpr ⟨p.kept hx, hn⟩)).1 (memM.mp hx).2,
    hge_b2_mem_F := fun x hx ge => by
      have hc := p.high _ hx ge
      by_contra hn
      have le := (hC_sdiff_F x (Finset.mem_sdiff.mpr ⟨hc, hn⟩)).2.2
      omega,
    hF_unmarked_deg_le := fun x hx nm => k.bound (p.centers (hF_sub_C hx)) (fun h => nm (memM.mp h).2),
    hC_sdiff_F := hC_sdiff_F,
    hcontact := fun _ h => p.contact k h }, surplus_cast_one hsurp_nat⟩

namespace LocalCount

/-- The family for transporting the mark bound. It also works at the
short target when there is a single accessible class. -/
def FixedFamily (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (c : V → Fin r)
    (S X : Fin r) (g : V → Fin r) (j : Fin r) :=
  HasMaxAccess G r s g S j ∧ IsTargetClass G g S X ∧
  accClasses G g S = accClasses G c S ∧ marks G g S X = marks G c S X ∧
  ∀ i ∈ (accClasses G c S).erase X, colorClass g i = colorClass c i

lemma fixed_family (h : HasMaxAccess G r s c iS iL) (t : IsTargetClass G c iS X) :
    CleanFamily G r s iS X (FixedFamily G s c iS X) := by
  refine ⟨⟨c,iL,h,t,rfl,rfl,fun _ _ => rfl⟩,fun _ _ a => ⟨a.1,a.2.1⟩,?_⟩
  intro a j g i ha hg e
  obtain ⟨mx,ta,eq,mm,fix⟩ := ha
  obtain ⟨eq',mg,tg⟩ := exchange_access mx ta hg e
  refine ⟨mg,tg,eq'.trans eq,(exchange_marks ta.mem_acc e eq').trans mm,?_⟩
  intro y hy
  exact (e.1 y (by rw [eq]; exact hy)).trans (fix _ hy)

omit [Fintype V] in
lemma zero_cost (b : ℕ) : IsCostFn b (fun (_ : V) _ => 0) :=
  ⟨fun _ _ => le_rfl,fun _ _ _ _ => le_rfl,fun _ _ _ => rfl⟩

lemma fixed_reduction (m : IsMinCounterexample r s G) (h : HasMaxAccess G r s c iS iL)
    (t : IsTargetClass G c iS X) :
    X ≠ iS ∧ ∃ (g : V → Fin r) (j : Fin r), FixedFamily G s c iS X g j ∧
      Nonempty (ExhaustiveReduction G s g iS X) := by
  have fam := fixed_family h t
  obtain ⟨g,j,hg,ph,lg,_,cl,no⟩ := exists_clean_minimizer m _ fam
    (fun _ _ a => inaccCount_ge_two m a.1.1) (fun _ _ => 0) (fun _ _ _ => zero_cost _)
  obtain ⟨ne,red⟩ := exists_exhaustive_reduction m fam (inaccCount_ge_two m hg.1.1)
    (fun _ _ => 0) (zero_cost _) hg ph lg cl no
  exact ⟨ne,g,j,hg,red⟩

end LocalCount

theorem accCount_ge_two (hmin : IsMinCounterexample r s G)
    (hmax : HasMaxAccess G r s c iS iL) : 2 ≤ accCount G c iS := by
  by_contra hn
  have one : accCount G c iS = 1 := by have := accCount_pos G c iS; omega
  have t : IsTargetClass G c iS iS := Or.inl ⟨one,rfl⟩
  exact (fixed_reduction hmin hmax t).1 rfl

lemma ExhaustiveReduction.mark_surplus (p : ExhaustiveReduction G s c iS X) :
    (2 : ℤ) ≤ ∑ x ∈ marks G c iS X, ((degIn G (Bset G c iS) x : ℤ) -
      2 * (inaccCount G c iS : ℤ)) := by
  have sub : marks G c iS X ⊆ p.F := p.hM_sub_F
  have h := p.hsurplus_int
  rw [← Finset.sum_sdiff sub] at h
  have le : ∑ x ∈ p.F \ marks G c iS X, ((degIn G (Bset G c iS) x : ℤ) -
      2 * (inaccCount G c iS : ℤ)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp hx
    have := p.hF_unmarked_deg_le x hf (fun mv => hn (Finset.mem_filter.mpr ⟨p.hF_X hf,mv⟩))
    omega
  omega

/-- The two mark inequalities apply to the original maximum-access
coloring, regardless of which member of its family minimizes the cost. -/
theorem markbound_of_maxAccess (hmin : IsMinCounterexample r s G)
    (hmax : HasMaxAccess G r s c iS iL) (ht : IsTerminal G c iS X) (hXS : X ≠ iS) :
    let M := (colorClass c X).filter (IsMovable G c iS)
    (2 : ℤ) ≤ ∑ x ∈ M, ((degIn G (Bset G c iS) x : ℤ) - 2 * (inaccCount G c iS : ℤ)) ∧
    ∑ x ∈ M, ((degIn G (Bset G c iS) x : ℤ) - 2 * (inaccCount G c iS : ℤ)) ≤
      ∑ x ∈ M, ((missedOtherAcc G c iS X x : ℤ) + epsInt G r x -
        (inaccCount G c iS : ℤ) + 1) := by
  intro M
  have t : IsTargetClass G c iS X := Or.inr ⟨accCount_ge_two hmin hmax,ht.1,hXS,ht.2.2⟩
  obtain ⟨_,g,j,hg,⟨red⟩⟩ := fixed_reduction hmin hmax t
  obtain ⟨mx,_,eq,mm,fix⟩ := hg
  constructor
  · have hb : inaccCount G g iS = inaccCount G c iS := by
      unfold inaccCount inaccClasses; rw [eq]
    have h := red.mark_surplus
    rw [hb,mm] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl ?_))
    intro x hx
    have hx' : x ∈ marks G g iS X := by rw [mm]; exact hx
    rw [retained_degree hmax.1.2.1 mx.1.2.1 eq fix (memM.mp hx).1 (memM.mp hx').1]
  · apply Finset.sum_le_sum
    intro x _
    have := LocalCount.budget ht.1 x
    omega

end Conclusions
end
end KKOre
