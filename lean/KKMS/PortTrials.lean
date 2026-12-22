module

public import KKMS.LinearDecision
public import KKMS.DenseLift

@[expose] public section

/-! Lemma 7.3 for large palettes. If adding xy made the remainder
basic, x and y lie in one clique part. Adding xz cannot also make
it basic. In fact the new clique would require r-2 common neighbors,
but the first partition allows at most two. -/

namespace KKMS.PortTrials

open SimpleGraph Finset Imbalance ImbalanceRegular DenseLift

variable {n r : ℕ} (G : SimpleGraph (Fin n))

lemma symmetric (x y : Fin n) : addEdge G x y = addEdge G y x := by
  ext u v
  change (G.Adj u v ∨ (x ≠ y ∧ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)))) ↔
    (G.Adj u v ∨ (y ≠ x ∧ ((u = y ∧ v = x) ∨ (u = x ∧ v = y))))
  rw [@ne_comm _ x y, @or_comm (u = x ∧ v = y) (u = y ∧ v = x)]

lemma clique_part {P : Finset (Fin n)} (hr : 6 ≤ r) (h : IsBasicPart G r P) :
    P.card = r ∧ IsCliqueIn G P := by
  rcases h with hc | ⟨T, ht, _⟩
  · exact hc
  · have hn : templatesFor r = [] := by
      rw [show r = (r - 6) + 6 by omega]
      rfl
    rw [hn] at ht
    cases ht

lemma used_edge {V : Finset (Fin n)} {x y : Fin n} (hn : ¬ HasBasicDecomp G V r)
    {ps : List (Finset (Fin n))} (hp : ps.Pairwise Disjoint) (hc : ps.foldr (· ∪ ·) ∅ = V)
    (ha : ∀ P ∈ ps, IsBasicPart (addEdge G x y) r P) :
    ¬ G.Adj x y ∧ ∃ P ∈ ps, x ∈ P ∧ y ∈ P := by
  refine ⟨fun h => hn (hasBasicDecomp_of_addEdge_between_parts G hp hc ha (Or.inl h)), ?_⟩
  by_contra h
  exact hn (hasBasicDecomp_of_addEdge_between_parts G hp hc ha
    (Or.inr (fun P hP hxy => h ⟨P, hP, hxy⟩)))

lemma third {P V : Finset (Fin n)} {x y : Fin n}
    (h : HasBasicDecomp (addEdge G x y) V r)
    (hw : ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ ¬ HasBasicDecomp (addEdge G u v) V r) :
    (P \ {x,y}).Nonempty := by
  obtain ⟨u, hu, v, hv, hne, hn⟩ := hw
  by_contra hc
  have hs (w : Fin n) (hm : w ∈ P) : w = x ∨ w = y := by
    by_contra hh
    exact hc ⟨w, mem_sdiff.mpr ⟨hm, by simpa using hh⟩⟩
  rcases hs u hu with e | e <;> rcases hs v hv with e' | e'
  · exact hne (e.trans e'.symm)
  · rw [e, e'] at hn; exact hn h
  · rw [e, e', symmetric G y x] at hn; exact hn h
  · exact hne (e.trans e'.symm)

variable [DecidableRel G.Adj]

lemma outside {V A : Finset (Fin n)} {x : Fin n} (hdeg : ∀ u ∈ V, degIn G V u ≤ r)
    (hs : A ⊆ V) (hp : IsBasicPart G r A) (hx : x ∈ A) :
    (nbrsIn G (V \ A) x).card ≤ 1 := by
  have h := degIn_sdiff G hs x
  have hu := hdeg x (hs hx)
  have hl := basicPart_min_deg G hp x hx
  change degIn G (V \ A) x ≤ 1
  omega

set_option maxHeartbeats 800000 in
theorem second {V : Finset (Fin n)} {x y z : Fin n} (hr : 6 ≤ r)
    (hn : ¬ HasBasicDecomp G V r) (hd : ∀ u ∈ V, degIn (addEdge G x y) V u ≤ r)
    (h : HasBasicDecomp (addEdge G x y) V r) (hz : z ∈ V) (hzx : z ≠ x) (hzy : z ≠ y) :
    ¬ HasBasicDecomp (addEdge G x z) V r := by
  obtain ⟨ps, hp, hc, ha⟩ := h
  obtain ⟨_, A, hA, hxA, _⟩ := used_edge G hn hp hc ha
  obtain ⟨Z, hZ, hzZ⟩ := mem_decomp_exists_part hc hz
  rintro ⟨qs, hq, hcov, hall⟩
  obtain ⟨hxz, B, hB, hxB, hzB⟩ := used_edge G hn hq hcov hall
  have hza : z ∉ A := by
    intro hzA
    have he := (clique_part _ hr (ha A hA)).2 x hxA z hzA hzx.symm
    rcases he with he | ⟨_, ⟨_, he⟩ | ⟨_, he⟩⟩
    · exact hxz he
    · exact hzy he
    · exact hzx he
  have hdj := pairwise_disjoint_of_ne hp hA hZ (fun e => hza (e.symm ▸ hzZ))
  have hsA := outside _ hd (part_subset_of_cov hc hA) (ha A hA) hxA
  have hsZ := outside _ hd (part_subset_of_cov hc hZ) (ha Z hZ) hzZ
  obtain ⟨hBc, hcl⟩ := clique_part _ hr (hall B hB)
  let W := (B.erase x).erase z
  have hW : W.card = r - 1 - 1 := by
    rw [show W = (B.erase x).erase z from rfl, card_erase_of_mem (mem_erase.mpr ⟨hzx, hzB⟩),
      card_erase_of_mem hxB, hBc]
  let J := addEdge G x y
  have hsub : W ⊆ nbrsIn J (V \ A) x ∪ nbrsIn J (V \ Z) z := by
    intro w hw
    obtain ⟨hwz, hx⟩ := mem_erase.mp hw
    obtain ⟨hwx, hwB⟩ := mem_erase.mp hx
    have hwV := part_subset_of_cov hcov hB hwB
    have hedge (u : Fin n) (hu : u ∈ B) (hne : w ≠ u) : J.Adj u w := by
      rcases hcl u hu w hwB hne.symm with he | ⟨_, ⟨_, he⟩ | ⟨_, he⟩⟩
      · exact Or.inl he
      · exact (hwz he).elim
      · exact (hwx he).elim
    by_cases hm : w ∈ A
    · exact mem_union_right _ ((mem_nbrsIn J).mpr
        ⟨mem_sdiff.mpr ⟨hwV, disjoint_left.mp hdj hm⟩, hedge z hzB hwz⟩)
    · exact mem_union_left _ ((mem_nbrsIn J).mpr ⟨mem_sdiff.mpr ⟨hwV, hm⟩, hedge x hxB hwx⟩)
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hsA hsZ))
  omega

/-- One rigidity test. If it fails to give a usable edge, the second
edge needs no test. Its endpoint colors differ by construction. -/
def select (V P : Finset (Fin n)) (f : Fin n → Fin r) (x y : Fin n) :
    (Fin n × Fin n) × LinearDecisionCost :=
  let trial := Linear.rigidity (addEdge G x y) V r 0
  if trial.1 then
    let z := pick (P \ {x,y}) x
    if f x = f z then ((y,z), trial.2) else ((x,z), trial.2)
  else ((x,y), trial.2)

lemma degree_after {V P : Finset (Fin n)} {x y : Fin n}
    (hd : ∀ u ∈ V, degIn G V u ≤ r)
    (hport : ∀ u ∈ P, degIn G V u < r) (hx : x ∈ P) (hy : y ∈ P) :
    ∀ u ∈ V, degIn (addEdge G x y) V u ≤ r := by
  intro u hu
  apply (degIn_addEdge_le G V u).trans
  split
  next h =>
    rcases h with h | h
    · exact hport u (h.symm ▸ hx)
    · exact hport u (h.symm ▸ hy)
  next => exact hd u hu

set_option maxHeartbeats 1000000 in
theorem select_spec {V P : Finset (Fin n)} {x y : Fin n} {f : Fin n → Fin r}
    (hr : 6 ≤ r) (hrn : r < n) (hd : ∀ u ∈ V, degIn G V u ≤ r)
    (hp : P ⊆ V) (hport : ∀ u ∈ P, degIn G V u < r)
    (he : IsEqualOn G V r f) (hx : x ∈ P) (hy : y ∈ P) (hf : f x ≠ f y)
    (hn : ¬ HasBasicDecomp G V r)
    (hw : ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ ¬ HasBasicDecomp (addEdge G u v) V r) :
    let out := select G V P f x y
    let u := out.1.1
    let v := out.1.2
    u ∈ P ∧ v ∈ P ∧ f u ≠ f v ∧ IsEqualOn (addEdge G u v) V r f ∧
      (∀ w ∈ V, degIn (addEdge G u v) V w ≤ r) ∧
      ¬ HasBasicDecomp (addEdge G u v) V r ∧
      out.2.Valid n r (addEdge G x y).edgeFinset.card := by
  have hm (a b : Fin n) (hab : f a ≠ f b) : IsEqualOn (addEdge G a b) V r f := by
    refine ⟨?_, he.2⟩
    intro u hu v hv huv
    rcases huv with h | ⟨_, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact he.1 u hu v hv h
    · exact hab
    · exact hab.symm
  have hdeg := degree_after G hd hport hx hy
  have ho : HasOreOn (addEdge G x y) V (2 * r) := fun u hu v hv _ => by
    rw [two_mul]
    exact Nat.add_le_add (hdeg u hu) (hdeg v hv)
  have hk := kFree_succ_of_properOn _ (hm x y hf).1
  have ht := Linear.rigidity_spec (addEdge G x y) (pops := 0) (by omega) (by omega) hrn
    (Nat.zero_le _) ho hk
  have hi := isRigidOn_iff_hasBasicDecomp _ (by omega : 3 ≤ r) ho hk
  dsimp only [select]
  by_cases hb : (Linear.rigidity (addEdge G x y) V r 0).1 = true
  · have hbasic := (hi.mp (ht.1.mp hb)).2
    let z := pick (P \ {x,y}) x
    have hz : z ∈ P \ {x,y} := picked (third G hbasic hw) x
    obtain ⟨hzP, hne⟩ := mem_sdiff.mp hz
    have hzx : z ≠ x := fun h => hne (mem_insert.mpr (Or.inl h))
    have hzy : z ≠ y := fun h => hne (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
    rw [ite_eq_left hb]
    by_cases hcol : f x = f z
    · rw [ite_eq_left hcol]
      have hdiff := show f y ≠ f z from fun e => hf (hcol.trans e.symm)
      have hbasic' : HasBasicDecomp (addEdge G y x) V r := by rw [symmetric G y x]; exact hbasic
      exact ⟨hy, hzP, hdiff, hm _ _ hdiff, degree_after G hd hport hy hzP,
        second G hr hn (degree_after G hd hport hy hx) hbasic' (hp hzP) hzy hzx, ht.2⟩
    · rw [ite_eq_right hcol]
      exact ⟨hx, hzP, hcol, hm _ _ hcol, degree_after G hd hport hx hzP,
        second G hr hn hdeg hbasic (hp hzP) hzx hzy, ht.2⟩
  · rw [ite_eq_right hb]
    exact ⟨hx, hy, hf, hm _ _ hf, hdeg, fun h => hb (ht.1.mpr (hi.mpr ⟨hdeg,h⟩)), ht.2⟩

def ports (V Q : Finset (Fin n)) : Finset (Fin n) :=
  Q.biUnion (fun q => nbrsIn G (V \ Q) q)

def largeTrial (V Q : Finset (Fin n)) (f : Fin n → Fin r) :
    Option ((Fin n × Fin n) × LinearDecisionCost) :=
  let P := ports G V Q
  if h : P.Nonempty then
    let x := P.min' h
    let y := pick (P.filter (fun t => f x ≠ f t)) x
    some (select G (V \ Q) P f x y)
  else none

set_option maxHeartbeats 1200000 in
/-- The only premises concern the current graph, the given equal coloring
and the selected clique. No witness for a successful port pair is required. -/
theorem largeTrial_spec {V Q : Finset (Fin n)} {s : ℕ} {f : Fin n → Fin r}
    (hr : 6 ≤ r) (hd : ∀ v ∈ V, degIn G V v ≤ r)
    (hn : ¬ HasBasicDecomp G V r) (he : IsEqualOn G V r f) (hc : V.card = r * s)
    (hQ : Q ⊆ V) (hsize : Q.card = r) (hcl : IsCliqueIn G Q)
    (hall : ∀ q ∈ Q, degIn G (V \ Q) q = 1) :
    let H := V \ Q
    let P := ports G V Q
    ∃ x ∈ P, ∃ y ∈ P, ∃ cost, largeTrial G V Q f = some ((x,y),cost) ∧
      f x ≠ f y ∧ IsEqualOn (addEdge G x y) H r f ∧
      (∀ u ∈ H, degIn (addEdge G x y) H u ≤ r) ∧
      ¬ HasBasicDecomp (addEdge G x y) H r ∧
      ∃ a ∈ P, ∃ b ∈ P, cost.Valid n r (addEdge G a b).edgeFinset.card := by
  let H := V \ Q
  let P := ports G V Q
  have hP : P ⊆ H := by
    intro u hu
    obtain ⟨q, _, hqu⟩ := mem_biUnion.mp hu
    exact ((mem_nbrsIn G).mp hqu).1
  have hport : ∀ u ∈ P, degIn G H u < r := by
    intro u hu
    obtain ⟨q, hq, hqu⟩ := mem_biUnion.mp hu
    have hpos : 1 ≤ degIn G Q u := card_pos.mpr
      ⟨q, (mem_nbrsIn G).mpr ⟨hq, ((mem_nbrsIn G).mp hqu).2.symm⟩⟩
    have huV := hd u (sdiff_subset (hP hu))
    have hsum := degIn_sdiff G hQ u
    unfold H
    omega
  have hdeg : ∀ u ∈ H, degIn G H u ≤ r :=
    fun u hu => (degIn_mono G sdiff_subset u).trans (hd u (sdiff_subset hu))
  have hnH : ¬ HasBasicDecomp G H r :=
    fun h => hn (hasBasicDecomp_of_insert_part G hQ (Or.inl ⟨hsize, hcl⟩) h)
  have heH := (isEqualOn_sdiff_clique G (by omega) hc he hQ hsize hcl).2
  obtain ⟨u, hu, v, hv, huv, _, hgood⟩ := exists_nonbasic_port_pair G (by omega) hd
    (kFree_succ_of_properOn G he.1) hn hQ hsize hcl hall
  have hw : ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ¬ HasBasicDecomp (addEdge G a b) H r :=
    ⟨u, hu, v, hv, huv, hgood⟩
  have hp : P.Nonempty := ⟨u, hu⟩
  let x := P.min' hp
  have hx : x ∈ P := min'_mem P hp
  have hrn : r < n := by
    have hl : (insert x Q).card ≤ n := by simpa using card_le_univ (insert x Q)
    rw [card_insert_of_notMem (mem_sdiff.mp (hP hx)).2, hsize] at hl
    exact hl
  have himg : Q.image f = univ := by
    have hinj : Set.InjOn f (Q : Set (Fin n)) := by
      intro a ha b hb e
      by_contra hne
      exact he.1 a (hQ ha) b (hQ hb) (hcl a ha b hb hne) e
    exact eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_image_of_injOn hinj, hsize, card_univ, Fintype.card_fin])
  have hy : (P.filter (fun t => f x ≠ f t)).Nonempty := by
    obtain ⟨q, hq, hf⟩ := mem_image.mp (himg.symm ▸ mem_univ (f x))
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (nbrsIn G H q).card from (hall q hq).ge)
    obtain ⟨hzH, hqz⟩ := (mem_nbrsIn G).mp hz
    exact ⟨z, mem_filter.mpr ⟨mem_biUnion.mpr ⟨q, hq, hz⟩,
      fun e => he.1 q (hQ hq) z (sdiff_subset hzH) hqz (hf.trans e)⟩⟩
  let y := pick (P.filter (fun t => f x ≠ f t)) x
  have hy' : y ∈ P ∧ f x ≠ f y := mem_filter.mp (picked hy x)
  let out := select G H P f x y
  obtain ⟨ha, hb, hf, heq, hd', hn', hcost⟩ :=
    select_spec G hr hrn hdeg hP hport heH hx hy'.1 hy'.2 hnH hw
  refine ⟨out.1.1, ha, out.1.2, hb, out.2, ?_, hf, heq, hd', hn', x, hx, y, hy'.1, hcost⟩
  dsimp only [largeTrial]
  rw [dite_eq_left hp]

end KKMS.PortTrials
