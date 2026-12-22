module

public import KKOre.CLSW

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section

set_option maxHeartbeats 2200000
universe u
variable {V : Type u} {G : SimpleGraph V} {S D U Q : Finset V} {r s : ℕ}

def Flat (p : Fin r → ℕ) := ∀ i j, p i = p j

def Almost (p : Fin r → ℕ) :=
  ∃ (s : ℕ) (a b : Fin r), a ≠ b ∧ p a + 1 = s ∧ p b = s + 1 ∧
    ∀ j, j ≠ a → j ≠ b → p j = s

def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) :=
  ∃ c : V → Fin r, Part G S c ∧ Almost (mass S c)

def Rigid (G : SimpleGraph V) (S : Finset V) (r : ℕ) :=
  ∀ c : V → Fin r, Part G S c → Flat (mass S c)

def Bi (G : SimpleGraph V) (r : ℕ) (D : Finset V) :=
  IsExceptionalBicliqueAt r (G.induce (D : Set V))

lemma bi_size (h : Bi G r D) : D.card = 2*r := by
  have := bi_card h
  rwa [show Fintype.card (D : Set V) = D.card by convert Fintype.card_coe D] at this

lemma bi_bad (hr : 2 ≤ r) (h : Bi G r D) : Bad G r D := by
  refine ⟨?_,Or.inr (Or.inl ⟨hr,h⟩)⟩
  obtain ⟨_,_,lo,hi,⟨e⟩⟩ := h
  exact conn_iso e.symm (completeBipartiteGraph_connected lo (by omega))

lemma distinct (hr : 2 ≤ r) : ∃ a b : Fin r, a ≠ b :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this⟩

lemma bi_profile (hr : 2 ≤ r) (h : Bi G r D) {a b : Fin r} (ab : a ≠ b) :
    ∃ c : V → Fin r, Part G D c ∧ mass D c a = 1 ∧ mass D c b = 3 ∧
      ∀ j, j ≠ a → j ≠ b → mass D c j = 2 := by
  obtain ⟨g,_,hg,gs,gl,go⟩ := bi_near hr h ab
  obtain ⟨f,hf,m⟩ := pull (G := G) (S := D) (fun _ => Iff.rfl) (by omega) hg
  refine ⟨f,hf,by rw [m]; omega,by rw [m]; exact gl,fun j h' h'' => ?_⟩
  rw [m]; exact go j h' h''

lemma flat_mass {c : V → Fin r} (h : Flat (mass S c)) (i : Fin r) :
    S.card = r * mass S c i := by
  calc
    _ = ∑ j, mass S c j := (mass_sum S c).symm
    _ = ∑ _j : Fin r, mass S c i := Finset.sum_congr rfl (fun j _ => h j i)
    _ = _ := by simp

lemma part_of_iso {A : Set V} (e : G.induce A ≃g completeGraph (Fin r)) (sA : (S : Set V) = A) :
    G.IsNClique r S := by
  subst A
  exact clique_iff.mp ⟨e⟩

lemma flat_no_near (h : Rigid G S r) : ¬ Near G S r := by
  rintro ⟨f,hf,n,a,b,_,ha,hb,_⟩
  have := h f hf a b
  omega

lemma combine_bi (hr : 3 ≤ r) (sub : D ⊆ S) (hb : Bi G r D)
    (sep : ∀ x ∈ D, ∀ y ∈ S, G.Adj x y → y ∈ D)
    {c : V → Fin r} (hp : Part G (S \ D) c) (a b : Fin r) (ab : a ≠ b) :
    ∃ f : V → Fin r, Part G S f ∧
      mass S f a = mass (S \ D) c a + 1 ∧ mass S f b = mass (S \ D) c b + 3 ∧
      ∀ j, j ≠ a → j ≠ b → mass S f j = mass (S \ D) c j + 2 := by
  obtain ⟨d,hd,ha,hb',oth⟩ := bi_profile (by omega) hb ab
  obtain ⟨f,hf,sz,_⟩ := glue (away S D) hd hp (by
    intro x hx y hy e
    obtain ⟨ys,ny⟩ := Finset.mem_sdiff.mp hy
    exact (ny (sep _ hx _ ys e)).elim)
  rw [sdiff_join sub] at hf sz
  refine ⟨f,hf,by rw [sz,ha,Nat.add_comm],by rw [sz,hb',Nat.add_comm],fun j h h' => ?_⟩
  rw [sz,oth j h h',Nat.add_comm]

lemma cancel (hr : 3 ≤ r) (sub : D ⊆ S) (hb : Bi G r D)
    (sep : ∀ x ∈ D, ∀ y ∈ S, G.Adj x y → y ∈ D) (hn : Near G (S \ D) r) :
    Good G S r := by
  obtain ⟨c,hc,k,a,b,ab,ha,hb',oth⟩ := hn
  obtain ⟨f,hf,fb,fa,fo⟩ := combine_bi hr sub hb sep hc b a (Ne.symm ab)
  have h : ∀ i, mass S f i = k+2 := by
    intro i
    by_cases ia : i = a
    · rw [ia,fa]; omega
    by_cases ib : i = b
    · rw [ib,fb]; omega
    rw [fo i ib ia,oth i ia ib]
  exact ⟨f,hf,fun i j => by rw [h i,h j]; omega⟩

lemma combine_unequal (hr : 3 ≤ r) (sub : D ⊆ S) (hb : Bi G r D)
    (sep : ∀ x ∈ D, ∀ y ∈ S, G.Adj x y → y ∈ D)
    {c : V → Fin r} (hp : Part G (S \ D) c) (he : Balanced (mass (S \ D) c))
    (hn : ¬ Flat (mass (S \ D) c)) : Good G S r := by
  unfold Flat at hn
  push Not at hn
  obtain ⟨i,j,hij⟩ := hn
  have ex : ∃ a b, mass (S \ D) c b < mass (S \ D) c a := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨j,i,h⟩
    exact ⟨i,j,h⟩
  obtain ⟨a,b,ab⟩ := ex
  obtain ⟨f,hf,fa,fb,fo⟩ := combine_bi hr sub hb sep hp a b (fun e => ab.ne (by rw [e]))
  have range : ∀ v, mass (S \ D) c b + 2 ≤ mass S f v ∧
      mass S f v ≤ mass (S \ D) c b + 3 := by
    intro v
    have := he a b
    by_cases va : v = a
    · rw [va,fa]; omega
    by_cases vb : v = b
    · rw [vb,fb]; omega
    rw [fo v va vb]
    have := he a v
    have := he v b
    omega
  exact ⟨f,hf,fun i j => by have := range i; have := range j; omega⟩

lemma near_of_flat (hr : 3 ≤ r) (sub : D ⊆ S) (hb : Bi G r D)
    (sep : ∀ x ∈ D, ∀ y ∈ S, G.Adj x y → y ∈ D)
    {c : V → Fin r} (hp : Part G (S \ D) c) (he : Flat (mass (S \ D) c)) :
    Near G S r := by
  obtain ⟨a,b,ab⟩ := distinct (by omega : 2 ≤ r)
  obtain ⟨f,hf,fa,fb,fo⟩ := combine_bi hr sub hb sep hp a b ab
  exact ⟨f,hf,mass (S \ D) c a+2,a,b,ab,by omega,by rw [fb,he b a],
    fun j ja jb => by rw [fo j ja jb,he j a]⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma no_component_clique (hr : 0 < r) (ho : HasOreDegreeLe G (2*r))
    (h : ∀ C : G.ConnectedComponent,
      ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin (r+1)))) : G.CliqueFree (r+1) := by
  intro Q hq
  have ho' : Ore G Finset.univ r := fun _ _ _ _ e => by rw [deg_all,deg_all]; exact ho _ _ e
  have hi : Q ∈ blocks G Finset.univ r := in_blocks.mpr ⟨Finset.subset_univ _,clique_bad hq⟩
  obtain ⟨C,eq⟩ := component_of_closed (clique_bad hq).1
    (fun v hv y => block_closed hr ho' hi _ hv y (Finset.mem_univ _))
  apply h C
  rw [eq]; exact clique_iff.mpr hq

lemma local_bi (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hr : 3 ≤ r)
    (ho : Ore G S r) (cf : ∀ Q ⊆ S, ¬ G.IsNClique (r+1) Q) (fail : ¬ Good G S r) :
    ∃ D ⊆ S, Bi G r D ∧ ∀ x ∈ D, ∀ y ∈ S, G.Adj x y → y ∈ D := by
  by_contra hn
  apply fail
  apply clean kk (by omega) ho
  intro D hD
  rcases bad_kind (by omega) ho hD with h|⟨_,h⟩|⟨h,_⟩
  · exact cf D (in_blocks.mp hD).1 h
  · exact hn ⟨D,(in_blocks.mp hD).1,h,block_closed (by omega) ho hD⟩
  omega

-- Remove one saturated biclique. A short and a long class in the remainder
-- cancel the two exceptional class sizes in the biclique. Only a flat
-- remainder can force us to return an almost equitable coloring.
lemma local_alt (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hr : 3 ≤ r)
    (ho : Ore G S r) (cf : ∀ Q ⊆ S, ¬ G.IsNClique (r+1) Q) : Good G S r ∨ Near G S r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : Good G S r
    · exact Or.inl h
    obtain ⟨D,sub,hb,sep⟩ := local_bi kk hr ho cf h
    have lt : S \ D ⊂ S := by
      obtain ⟨v,hv⟩ := bad_nonempty (bi_bad (by omega) hb)
      exact ⟨Finset.sdiff_subset,fun e => (Finset.mem_sdiff.mp (e (sub hv))).2 hv⟩
    rcases ih _ lt (ore_sub ho Finset.sdiff_subset)
        (fun Q hq => cf Q (hq.trans Finset.sdiff_subset)) with ⟨c,hc,he⟩|hn
    · by_cases fl : Flat (mass (S \ D) c)
      · exact Or.inr (near_of_flat hr sub hb sep hc fl)
      exact Or.inl (combine_unequal hr sub hb sep hc he fl)
    exact Or.inl (cancel hr sub hb sep hn)

lemma has_bi_of_fail (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hr : 3 ≤ r)
    (ho : Ore G S r) (cf : G.CliqueFree (r+1)) (fail : ¬ Good G S r) :
    ∃ D ⊆ S, Bi G r D ∧ ∀ x ∈ D, ∀ y ∈ S, G.Adj x y → y ∈ D :=
  local_bi kk hr ho (fun Q _ => cf Q) fail

lemma good_or_near (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hr : 3 ≤ r)
    (ho : Ore G S r) (cf : G.CliqueFree (r+1)) : Good G S r ∨ Near G S r :=
  local_alt kk hr ho (fun Q _ => cf Q)

lemma remainder (kk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) (hr : 3 ≤ r)
    (ho : Ore G S r) (cf : G.CliqueFree (r+1)) (fail : ¬ Good G S r)
    (sub : D ⊆ S) (hb : Bi G r D) :
    r ∣ S.card ∧ (∃ c : V → Fin r, Part G (S \ D) c ∧ Flat (mass (S \ D) c)) ∧
      ¬ Near G (S \ D) r := by
  have sep := block_closed (by omega) ho (in_blocks.mpr ⟨sub,bi_bad (by omega) hb⟩)
  have no : ¬ Near G (S \ D) r := fun h => fail (cancel hr sub hb sep h)
  obtain ⟨c,hc,he⟩ := (good_or_near kk hr (ore_sub ho (T := S \ D) Finset.sdiff_subset) cf).resolve_right no
  have fl : Flat (mass (S \ D) c) := by
    by_contra h
    exact fail (combine_unequal hr sub hb sep hc he h)
  refine ⟨?_,⟨c,hc,fl⟩,no⟩
  let i : Fin r := ⟨0,by omega⟩
  refine ⟨mass (S \ D) c i + 2,?_⟩
  rw [mul_add,← flat_mass fl,← Finset.card_sdiff_add_card_eq_card sub,bi_size hb,
    Nat.mul_comm r 2]

omit [Fintype V] [DecidableRel G.Adj] in
lemma rigid_prevents (hr : 3 ≤ r) (sub : D ⊆ S) (hb : Bi G r D) (dv : r ∣ S.card)
    (eq : Rigid G (S \ D) r) : ¬ Good G S r := by
  obtain ⟨q,cq⟩ := dv
  rintro ⟨c,hp,he⟩
  have ha := eq c (part_sub hp Finset.sdiff_subset)
  have flat : Flat (mass D c) := by
    intro i j
    have hi := mass_exact he cq i
    have hj := mass_exact he cq j
    have mi := mass_add (away S D) c i
    have mj := mass_add (away S D) c j
    rw [sdiff_join sub] at mi mj
    have := ha i j
    omega
  apply odd_no_pairs hb (c := fun v : (D : Set V) => c v.val)
    (fun x y => hp _ (sub x.property) _ (sub y.property))
  intro i
  right
  rw [mass_restrict]
  have h := (flat_mass flat i).symm.trans (bi_size hb)
  rw [Nat.mul_comm 2 r] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

end
end KKOre.Full
