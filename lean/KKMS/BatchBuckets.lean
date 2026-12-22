module

public import KKMS.CutBuckets

@[expose] public section

/-! A batch uses the two score-one lists on its exceptional side.
After marking the low vertices, removing their closed neighborhoods
leaves only high candidates unless the batch is already full. -/

namespace KKMS.CutBuckets

open SimpleGraph Finset

variable {N k s u : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V A B : Finset (Fin N)}

def low (V : Finset (Fin N)) (k : ℕ) (t : Table N) : Table N :=
  fun i => (t i).filter fun x => degIn G V x < k

def lows (V A : Finset (Fin N)) (k : ℕ) : Pair N :=
  (low G V k (build G V A), low G V k (build G V (V \ A)))

def patchLow (V A B : Finset (Fin N)) (k : ℕ) (t : Table N) : Table N :=
  let D := changed G V A B
  fun i => (t i \ D) ∪ D.filter (fun x => x ∈ B ∧ key G V B x = i ∧ degIn G V x < k)

lemma patchLow_eq (ha : A ⊆ V) (hb : B ⊆ V) (k : ℕ) :
    patchLow G V A B k (low G V k (build G V A)) = low G V k (build G V B) := by
  rw [← rekey_eq G ha hb]
  funext i
  ext x
  simp only [patchLow,low,rekey,mem_union,mem_filter,mem_sdiff]
  tauto

def advanceLow (V A B : Finset (Fin N)) (k : ℕ) (t : Pair N) : Pair N :=
  (patchLow G V A B k t.1, patchLow G V (V \ A) (V \ B) k t.2)

theorem advanceLow_eq (ha : A ⊆ V) (hb : B ⊆ V) {t : Pair N} (ht : t = lows G V A k) :
    advanceLow G V A B k t = lows G V B k := by
  subst t
  exact Prod.ext (patchLow_eq G ha hb k)
    (patchLow_eq G (A := V \ A) (B := V \ B) sdiff_subset sdiff_subset k)

/-- Take a head and unlink its closed row before the next selection. -/
def mark (A : Finset (Fin N)) : ℕ → Finset (Fin N) → Finset (Fin N)
  | 0, _ => ∅
  | t+1, P =>
    if hp : P.Nonempty then
      let x := P.min' hp
      insert x (mark A t (P \ insert x (nbrsIn G A x)))
    else ∅

theorem mark_spec (A : Finset (Fin N)) :
    ∀ (t : ℕ) (P : Finset (Fin N)), P ⊆ A →
      let M := mark G A t P
      M ⊆ P ∧ M.card ≤ t ∧ IsIndep G M ∧
        (M.card < t → P ⊆ closedNbrsIn G A M) := by
  intro t
  induction t with
  | zero => intro P _; simp [mark,IsIndep]
  | succ t ih =>
    intro P hp
    rw [mark]
    by_cases hn : P.Nonempty
    · rw [dite_eq_left hn]
      let x := P.min' hn
      let R := P \ insert x (nbrsIn G A x)
      let L := mark G A t R
      have hLeq : (mark G A t R).card = L.card := rfl
      have hx : x ∈ P := min'_mem _ hn
      have hr : R ⊆ P := sdiff_subset
      obtain ⟨hl,hc,hi,hm⟩ := ih R (Subset.trans hr hp)
      have ha (y) (hy : y ∈ L) : ¬ G.Adj x y := fun e =>
        (mem_sdiff.mp (hl hy)).2 (mem_insert_of_mem ((mem_nbrsIn G).mpr ⟨hp (hr (hl hy)),e⟩))
      have hxl : x ∉ L := fun h => (mem_sdiff.mp (hl h)).2 (mem_insert_self _ _)
      refine ⟨insert_subset hx (Subset.trans hl hr),
        (card_insert_le x L).trans (Nat.succ_le_succ hc), ?_, ?_⟩
      · intro y hy z hz he
        rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hz with rfl | hz'
        · exact G.loopless.irrefl _ he
        · exact ha _ hz' he
        · exact ha _ hy' he.symm
        · exact hi _ hy' _ hz' he
      · intro h y hy
        change (insert x L).card < t + 1 at h
        rw [card_insert_of_notMem hxl] at h
        by_cases he : y ∈ insert x (nbrsIn G A x)
        · refine mem_filter.mpr ⟨hp hy,?_⟩
          rcases mem_insert.mp he with e | e
          · exact Or.inl (mem_insert.mpr (Or.inl e))
          · exact Or.inr ⟨x,mem_insert_self _ _,((mem_nbrsIn G).mp e).2⟩
        exact closedNbrsIn_mono_right G (subset_insert x L)
          (hm (by omega) (mem_sdiff.mpr ⟨hy,he⟩))
    rw [dite_eq_right hn]
    have hP : P = ∅ := not_nonempty_iff_eq_empty.mp hn
    subst P
    simp [IsIndep]

def scoreOne (A : Finset (Fin N)) (k s : ℕ) : ℤ :=
  1 - (k : ℤ) + 2 * ((A.card / s : ℕ) : ℤ)

lemma score_mem {t : Table N} (ht : t = build G V A) (k s : ℕ) (x : Fin N) :
    x ∈ t (scoreOne A k s) ↔ x ∈ A ∧ sideScore G V A k s x = 1 := by
  rw [ht,build,mem_filter]
  unfold scoreOne key sideScore
  exact and_congr_right (fun _ => by omega)

def batch (A : Finset (Fin N)) (k s u : ℕ) (t l : Table N) :
    Finset (Fin N) × Finset (Fin N) :=
  let j := scoreOne A k s
  let M := mark G A u (l j)
  let H := t j \ ShortStack.rows G A M
  (M, M ∪ mark G A (u - M.card) H)

theorem batch_spec (ho : HasStrictOreOn G V k) (ha : A ⊆ V) {t l : Table N}
    (ht : t = build G V A) (hl : l = low G V k (build G V A)) (s u : ℕ) :
    let out := batch G A k s u t l
    BatchProperties G V A k s u out.1 out.2 := by
  let j := scoreOne A k s
  let M := mark G A u (l j)
  let H := t j \ ShortStack.rows G A M
  let Z := mark G A (u - M.card) H
  have hL (x) : x ∈ l j ↔ x ∈ A ∧ degIn G V x < k ∧ sideScore G V A k s x = 1 := by
    rw [hl,low,mem_filter,← ht,score_mem G ht]
    tauto
  have htA : t j ⊆ A := fun x hx => ((score_mem G ht k s x).mp hx).1
  have hlA : l j ⊆ A := fun x hx => ((hL x).mp hx).1
  obtain ⟨hm,hmle,hmi,hmc⟩ := mark_spec G A u (l j) hlA
  have hmA : M ⊆ A := Subset.trans hm hlA
  have hhA : H ⊆ A := Subset.trans sdiff_subset htA
  obtain ⟨hz,hzle,hzi,hzc⟩ := mark_spec G A (u - M.card) H hhA
  have hzA : Z ⊆ A := Subset.trans hz hhA
  have hun (x) (hx : x ∈ H) : x ∉ closedNbrsIn G A M := by
    rw [← ShortStack.rows_eq (G := G) hmA]
    exact (mem_sdiff.mp hx).2
  have hsep (x) (hx : x ∈ M) (y) (hy : y ∈ Z) (e : G.Adj x y) : False :=
    hun y (hz hy) (mem_filter.mpr ⟨hzA hy,Or.inr ⟨x,hx,e⟩⟩)
  have hd : Disjoint M Z := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact hun x (hz hy) (mem_filter.mpr ⟨hzA hy,Or.inl hx⟩)
  have hmu : (M ∪ Z).card = M.card + Z.card := card_union_of_disjoint hd
  have hMeq : (mark G A u (l j)).card = M.card := rfl
  have hZeq : (mark G A (u - M.card) H).card = Z.card := rfl
  have hmp (x) (hx : x ∈ M) := ((hL x).mp (hm hx)).2
  change BatchProperties G V A k s u M (M ∪ Z)
  refine ⟨subset_union_left,union_subset hmA hzA,by omega,?_,hmp,?_,?_⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with g | g
    · exact hmi x h y g e
    · exact hsep x h y g e
    · exact hsep y g x h e.symm
    · exact hzi x h y g e
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact (hmp x h).2
    · exact ((score_mem G ht k s x).mp (mem_sdiff.mp (hz h)).1).2
  · intro hfail
    have hcover : l j ⊆ closedNbrsIn G A M := hmc (by omega)
    have hhigh (x) (hx : x ∈ H) : k ≤ degIn G V x := by
      have h := (score_mem G ht k s x).mp (mem_sdiff.mp hx).1
      exact le_of_not_gt (fun e => hun x hx (hcover ((hL x).mpr ⟨h.1,e,h.2⟩)))
    refine ⟨fun x hx hd' he => hcover ((hL x).mpr ⟨hx,hd',he⟩),?_⟩
    intro x hx hxk hs1 hn
    have hxH : x ∈ H := by
      refine mem_sdiff.mpr ⟨(score_mem G ht k s x).mpr ⟨hx,hs1⟩, ?_⟩
      rw [ShortStack.rows_eq (G := G) hmA]
      intro e
      rcases (mem_filter.mp e).2 with h | ⟨y,hy,he⟩
      · have := (hmp x h).1
        omega
      · exact hn y hy he.symm
    have hc : x ∈ closedNbrsIn G A Z := hzc (by omega) hxH
    rcases (mem_filter.mp hc).2 with h | ⟨y,hy,he⟩
    · exact mem_union_right _ h
    · exact (isIndep_high_of_strictOre G ho y (mem_filter.mpr ⟨ha (hzA hy),hhigh _ (hz hy)⟩)
        x (mem_filter.mpr ⟨ha hx,hxk⟩) he).elim

end KKMS.CutBuckets
