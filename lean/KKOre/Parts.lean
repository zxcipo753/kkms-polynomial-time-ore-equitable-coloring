module

public import KKOre.Balance
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
open scoped Finset
namespace KKOre.Full
noncomputable section

set_option maxHeartbeats 2200000

variable {V W : Type*} {G : SimpleGraph V} {r b t n s : ℕ}
  {S T U : Finset V} {c d : V → Fin r}

def Part (G : SimpleGraph V) (S : Finset V) (c : V → Fin r) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

def mass (S : Finset V) (c : V → Fin r) (i : Fin r) := (S.filter fun x => c x = i).card

def Balanced (p : Fin r → ℕ) := ∀ i j, p i ≤ p j + 1

def Good (G : SimpleGraph V) (S : Finset V) (r : ℕ) :=
  ∃ c : V → Fin r, Part G S c ∧ Balanced (mass S c)

def Independent (G : SimpleGraph V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

lemma part_sub (h : Part G S c) (sub : T ⊆ S) : Part G T c :=
  fun u hu v hv => h u (sub hu) v (sub hv)

lemma mass_sum (S : Finset V) (c : V → Fin r) : ∑ i, mass S c i = S.card :=
  (Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (s := S)
    (fun _ _ => Finset.mem_univ _)).symm

lemma mass_agree (h : ∀ v ∈ S, c v = d v) : mass S c = mass S d := by
  funext i
  unfold mass
  exact congrArg Finset.card (Finset.filter_congr (fun x hx => by rw [h x hx]))

lemma mass_add (h : Disjoint S T) (c : V → Fin r) (i : Fin r) :
    mass (S ∪ T) c i = mass S c i + mass T c i := by
  unfold mass
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) h)]

lemma mass_single (x : V) (c : V → Fin r) (i : Fin r) :
    mass {x} c i = if c x = i then 1 else 0 := by
  by_cases e : c x = i <;> simp [mass, Finset.filter_singleton, e]

lemma mass_insert {x : V} (hx : x ∉ S) (c : V → Fin r) (i : Fin r) :
    mass (insert x S) c i = mass S c i + if c x = i then 1 else 0 := by
  have eq : insert x S = ({x} : Finset V) ∪ S := by ext; simp
  have dis : Disjoint ({x} : Finset V) S := by
    rw [Finset.disjoint_left]
    intro z hz hs
    exact hx ((Finset.mem_singleton.mp hz) ▸ hs)
  rw [eq,mass_add dis,mass_single,Nat.add_comm]

lemma mass_restrict (S : Finset V) (c : V → Fin r) (i : Fin r) :
    (colorClass (fun v : (S : Set V) => c v.val) i).card = mass S c i := by
  refine Finset.card_bij (fun x _ => x.val)
    (fun x hx => Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_
  exact fun y hy => ⟨⟨y,(Finset.mem_filter.mp hy).1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩

lemma extend {A : Set V} [Fintype A] (ha : ∀ v, v ∈ S ↔ v ∈ A)
    (hr : 0 < r) (f : A → Fin r) :
    ∃ c : V → Fin r, (∀ v : A, c v.val = f v) ∧
      ∀ i, mass S c i = (colorClass f i).card := by
  let c : V → Fin r := fun v => if h : v ∈ A then f ⟨v,h⟩ else ⟨0,hr⟩
  have spec : ∀ v : A, c v.val = f v := fun v => by simp [c,v.property]
  refine ⟨c, spec, fun i => Eq.symm ?_⟩
  refine Finset.card_bij (fun v _ => v.val) (fun v hv =>
    Finset.mem_filter.mpr ⟨(ha _).mpr v.property, (spec v).trans (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_
  intro v hv
  obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hv
  exact ⟨⟨v,(ha v).mp hs⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (spec ⟨v,(ha v).mp hs⟩).symm.trans hi⟩,rfl⟩

lemma pull {A : Set V} [Fintype A] (ha : ∀ v, v ∈ S ↔ v ∈ A)
    (hr : 0 < r) {f : A → Fin r} (hf : IsProper (G.induce A) f) :
    ∃ c : V → Fin r, Part G S c ∧ ∀ i, mass S c i = (colorClass f i).card := by
  obtain ⟨c,hc,hn⟩ := extend ha hr f
  refine ⟨c, ?_, hn⟩
  intro x hx y hy h
  let a : A := ⟨x,(ha _).mp hx⟩
  let b' : A := ⟨y,(ha _).mp hy⟩
  exact fun e => hf a b' h ((hc a).symm.trans (e.trans (hc b')))

lemma good_iff (hr : 0 < r) :
    Good G S r ↔ EquitablyColorableFin (G.induce (S : Set V)) r := by
  constructor
  · rintro ⟨f,hp,he⟩
    let a := fun v : (S : Set V) => f v.val
    refine ⟨a,fun x y => hp _ x.property _ y.property,fun i j => ?_⟩
    change (colorClass a i).card ≤ (colorClass a j).card + 1
    rw [mass_restrict, mass_restrict]
    exact he i j
  · rintro ⟨f,hp,he⟩
    obtain ⟨c,hc,hn⟩ := pull (G := G) (S := S) (fun _ => Iff.rfl) hr (f := f) hp
    exact ⟨c,hc,fun i j => by rw [hn, hn]; exact he i j⟩

lemma good_all [Fintype V] : Good G Finset.univ r ↔ EquitablyColorableFin G r := by
  constructor
  · rintro ⟨f,hp,he⟩
    exact ⟨f,fun x y => hp x (Finset.mem_univ _) y (Finset.mem_univ _),he⟩
  · rintro ⟨f,hp,he⟩
    exact ⟨f,fun x _ y _ => hp x y,he⟩

lemma range_balanced {p : Fin r → ℕ} (h : Balanced p)
    (lo : r * s ≤ ∑ i, p i) (hi : (∑ i, p i) ≤ r * (s + 1)) (i : Fin r) :
    s ≤ p i ∧ p i ≤ s + 1 := by
  constructor
  · by_contra hn
    have lt : (∑ j, p j) < ∑ _j : Fin r, s :=
      Finset.sum_lt_sum (fun j _ => by have := h j i; omega) ⟨i,Finset.mem_univ _,by omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at lt
    omega
  · by_contra hn
    have lt : (∑ _j : Fin r, (s+1)) < ∑ j, p j :=
      Finset.sum_lt_sum (fun j _ => by have := h i j; omega) ⟨i,Finset.mem_univ _,by omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at lt
    omega

lemma mass_bound (h : Balanced (mass S c)) (lo : r * s ≤ S.card)
    (hi : S.card ≤ r * (s + 1)) (i : Fin r) :
    s ≤ mass S c i ∧ mass S c i ≤ s + 1 :=
  range_balanced h (by rwa [mass_sum]) (by rwa [mass_sum]) i

lemma mass_exact (h : Balanced (mass S c)) (eq : S.card = r * s) (i : Fin r) :
    mass S c i = s := by
  have lb := mass_bound h (s := s) eq.ge (by rw [eq]; exact Nat.mul_le_mul_left _ (by omega))
  by_contra hn
  have lt : (∑ _j : Fin r, s) < ∑ j, mass S c j :=
    Finset.sum_lt_sum (fun j _ => (lb j).1) ⟨i,Finset.mem_univ _,by have := lb i; omega⟩
  rw [mass_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at lt
  omega

lemma sdiff_join (h : T ⊆ S) : T ∪ (S \ T) = S := by
  ext x
  rw [Finset.mem_union, Finset.mem_sdiff]
  by_cases hx : x ∈ T
  · exact iff_of_true (Or.inl hx) (h hx)
  simp [hx]

lemma away (S T : Finset V) : Disjoint T (S \ T) :=
  Finset.disjoint_left.mpr fun _ ht hs => (Finset.mem_sdiff.mp hs).2 ht

lemma glue (h : Disjoint S T) (hc : Part G S c) (hd : Part G T d)
    (fit : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → c x ≠ d y) :
    ∃ f, Part G (S ∪ T) f ∧ (∀ i, mass (S ∪ T) f i = mass S c i + mass T d i) ∧
      (∀ v ∈ S, f v = c v) ∧ ∀ v ∈ T, f v = d v := by
  let f v := if v ∈ S then c v else d v
  have a : ∀ v ∈ S, f v = c v := fun v hv => by simp [f,hv]
  have b' : ∀ v ∈ T, f v = d v := fun v hv => by
    have hn : v ∉ S := fun hm => Finset.disjoint_left.mp h hm hv
    simp [f,hn]
  refine ⟨f,?_,fun i => by rw [mass_add h, mass_agree a, mass_agree b'],a,b'⟩
  intro u hu v hv e
  rcases Finset.mem_union.mp hu with hs | ht <;> rcases Finset.mem_union.mp hv with hs' | ht'
  · rw [a u hs, a v hs']; exact hc _ hs _ hs' e
  · rw [a u hs, b' v ht']; exact fit _ hs _ ht' e
  · rw [b' u ht, a v hs']; exact Ne.symm (fit _ hs' _ ht e.symm)
  · rw [b' u ht, b' v ht']; exact hd _ ht _ ht' e

lemma disjoint_palettes (h : Disjoint S T) (hc : Part G S c) {g : V → Fin b}
    (hg : Part G T g) (he : r + b = t) :
    ∃ (f : V → Fin t) (l : Fin r ↪ Fin t) (k : Fin b ↪ Fin t),
      Part G (S ∪ T) f ∧ (∀ i, mass (S ∪ T) f (l i) = mass S c i) ∧
      (∀ j, mass (S ∪ T) f (k j) = mass T g j) ∧
      (∀ a, (∃ i, l i = a) ∨ (∃ j, k j = a)) ∧ ∀ v ∈ S, f v = l (c v) := by
  let e : Fin r ⊕ Fin b ≃ Fin t := finSumFinEquiv.trans (finCongr he)
  let l : Fin r ↪ Fin t := ⟨fun i => e (.inl i), fun _ _ z => Sum.inl.inj (e.injective z)⟩
  let k : Fin b ↪ Fin t := ⟨fun i => e (.inr i), fun _ _ z => Sum.inr.inj (e.injective z)⟩
  have ne : ∀ i j, l i ≠ k j := fun _ _ z => by cases e.injective z
  obtain ⟨f,hf,sz,a,_⟩ := glue h
    (c := fun v => l (c v)) (d := fun v => k (g v))
    (G := G) (fun x hx y hy z => l.injective.ne (hc _ hx _ hy z))
    (fun x hx y hy z => k.injective.ne (hg _ hx _ hy z)) (fun _ _ _ _ _ => ne _ _)
  refine ⟨f,l,k,hf,fun i => ?_,fun j => ?_,?_,a⟩
  · rw [sz]
    simp [mass, l.injective.eq_iff, fun j => Ne.symm (ne i j)]
  · rw [sz]
    simp [mass, k.injective.eq_iff, fun i => ne i j]
  · intro a'
    obtain ⟨(i|j), h'⟩ := e.surjective a'
    · exact Or.inl ⟨i,h'⟩
    · exact Or.inr ⟨j,h'⟩

lemma add_independent (hs : S ⊆ T) (hi : Independent G S)
    (sz : s ≤ S.card ∧ S.card ≤ s+1) (hb : Good G (T \ S) b)
    (lo : b*s ≤ (T \ S).card) (up : (T \ S).card ≤ b*(s+1)) (eq : 1 + b = r) :
    Good G T r := by
  obtain ⟨g,hg,he⟩ := hb
  obtain ⟨f,l,k,hf,hl,hk,hall,_⟩ := disjoint_palettes (away T S)
    (c := fun _ => (0 : Fin 1)) (G := G) (fun x hx y hy e => (hi x hx y hy e).elim) hg eq
  rw [sdiff_join hs] at hf hl hk
  have rng : ∀ a, s ≤ mass T f a ∧ mass T f a ≤ s + 1 := by
    intro a
    rcases hall a with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · rw [hl]; simpa [mass, Subsingleton.elim i 0] using sz
    rw [hk]; exact mass_bound he lo up j
  exact ⟨f,hf,fun i j => by have := rng i; have := rng j; omega⟩

section Degrees
variable [Fintype V] [DecidableRel G.Adj]

def Ore (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (b : ℕ) :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → degIn G S u + degIn G S v ≤ 2 * b

lemma adj_in {x y : V} : y ∈ N_in G S x ↔ G.Adj x y ∧ y ∈ S := by
  simp [N_in]

lemma deg_mono (h : T ⊆ S) (v : V) : degIn G T v ≤ degIn G S v :=
  Finset.card_le_card fun _ hm => adj_in.mpr ⟨(adj_in.mp hm).1,h (adj_in.mp hm).2⟩

lemma deg_all (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degIn G Finset.univ v = G.degree v := by simp [degIn,N_in]

lemma deg_split (sub : T ⊆ S) (v : V) :
    degIn G T v + degIn G (S \ T) v = degIn G S v := by
  rw [← degIn_union_disjoint G (away S T),sdiff_join sub]

lemma deg_drop {x y : V} (hx : x ∈ S) (e : G.Adj y x) :
    degIn G (S.erase x) y + 1 = degIn G S y := by
  have h : N_in G (S.erase x) y = (N_in G S y).erase x := by
    ext z
    rw [adj_in,Finset.mem_erase,Finset.mem_erase,adj_in]
    tauto
  unfold degIn
  rw [h,Finset.card_erase_add_one (adj_in.mpr ⟨e,hx⟩)]

lemma deg_clique (h : G.IsClique (T : Set V)) {x : V} (hx : x ∈ T) :
    degIn G T x + 1 = T.card := by
  have e : N_in G T x = T.erase x := by
    ext y
    rw [adj_in,Finset.mem_erase]
    exact ⟨fun p => ⟨Ne.symm p.1.ne,p.2⟩,fun p => ⟨h hx p.2 (Ne.symm p.1),p.2⟩⟩
  unfold degIn
  rw [e,Finset.card_erase_add_one hx]

lemma ore_iff : Ore G S b ↔ HasOreDegreeLe (G.induce (S : Set V)) (2*b) := by
  constructor
  · intro ho x y h
    rw [degree_induce_eq_degIn,degree_induce_eq_degIn]
    exact ho _ x.property _ y.property h
  · intro ho x hx y hy h
    have hp := ho ⟨x,hx⟩ ⟨y,hy⟩ h
    rw [degree_induce_eq_degIn,degree_induce_eq_degIn] at hp
    exact hp

lemma ore_sub (ho : Ore G S b) (ht : T ⊆ S) : Ore G T b := by
  intro x hx y hy h
  exact (Nat.add_le_add (deg_mono ht _) (deg_mono ht _)).trans (ho _ (ht hx) _ (ht hy) h)

lemma ore_induce (ho : HasOreDegreeLe G n) (A : Set V) [Fintype A] :
    HasOreDegreeLe (G.induce A) n := by
  have le : ∀ x : A, (G.induce A).degree x ≤ G.degree x.val := by
    intro x
    rw [← card_neighborSet_eq_degree,← card_neighborSet_eq_degree]
    refine Fintype.card_le_of_injective
      (fun y : (G.induce A).neighborSet x => (⟨y.val.val,y.property⟩ : G.neighborSet x.val)) ?_
    rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h
    cases h
    rfl
  exact fun u v h => (Nat.add_le_add (le u) (le v)).trans (ho _ _ h)

end Degrees
end
end KKOre.Full
