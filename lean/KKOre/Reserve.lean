module

public import KKOre.Capacity
public import KKOre.LocalCount
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped Finset
open SimpleGraph KKOre.SpecGate KKOre.Poly Classical

namespace KKOre.Reserve

noncomputable section

/-!
# The two odd shores

The outer family allows a new short name and a new assignment of the
neighbors of y. Only the fixed subfamily is used for cleaning and the
cost estimate. The local reduction keeps the original graph on core
incidences and uses a separate payer graph H and sets B v of forbidden
reserve partners. The set called I in the proof is `missing`.
-/

abbrev DirectWitnesses {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (U P : Fin r) : Finset V :=
  (colorClass c U).filter (fun w => Misses G (colorClass c P) w)

abbrev IsOpenColoring {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : ℕ) (c : V → Fin r) (iS iL : Fin r) : Prop :=
  HasMaxAccess G r s c iS iL ∧
  min 2 (accCount G c iS - 1) ≤
    (((accClasses G c iS).erase iS).filter (fun U => MoveArc G c U iS)).card

abbrev IsPairedConfig {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : ℕ) (c : V → Fin r) (iS iL : Fin r) (y : V) : Prop :=
  IsOpenColoring G r s c iS iL ∧
  y ∈ Bset G c iS ∧
  G.neighborFinset y ⊆ Aset G c iS ∧
  (∀ w ∈ G.neighborFinset y, G.degree w = 2 * inaccCount G c iS + 1) ∧
  (N_in G (colorClass c iS) y).card = 1 ∧
  (∀ U ∈ (accClasses G c iS).erase iS,
    (DirectWitnesses G c U iS).card = 2 ∧
    N_in G (colorClass c U) y = DirectWitnesses G c U iS)

def PairedFamily {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : ℕ) (acc₀ : Finset (Fin r)) (X : Fin r) (y : V)
    (c : V → Fin r) (iS iL : Fin r) : Prop :=
  IsPairedConfig G r s c iS iL y ∧ accClasses G c iS = acc₀ ∧ X ∈ acc₀.erase iS

def PairedSubfamily {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : ℕ) (acc₀ : Finset (Fin r)) (iS₀ X : Fin r) (y : V) (c₀ : V → Fin r)
    (c : V → Fin r) (iL : Fin r) : Prop :=
  IsPairedConfig G r s c iS₀ iL y ∧
  accClasses G c iS₀ = acc₀ ∧
  X ∈ acc₀.erase iS₀ ∧
  colorClass c iS₀ = colorClass c₀ iS₀ ∧
  (∀ w ∈ G.neighborFinset y, c w = c₀ w)

def stdReserveCost {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) (x : V) (D : ℕ) : ℚ :=
  KKOre.Poly.costFn false b (G.degree x - 2 * b) D

open LocalCount SingleClass

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {r s b q : ℕ} {c g : V → Fin r} {S L X Y U P : Fin r}
  {x y z v w u t : V} {A D C T R E W I : Finset V} {F : Finset (Fin r)}

abbrev TerminalRule (G : SimpleGraph V) [DecidableRel G.Adj] (r s : ℕ) :=
  ∀ c S L X, IsOpenColoring G r s c S L →
    X ∈ (accClasses G c S).erase S → IsTerminal G c S X

abbrev OpenRule (G : SimpleGraph V) [DecidableRel G.Adj] (r s : ℕ) :=
  ∀ c S L X, IsOpenColoring G r s c S L →
    X ∈ (accClasses G c S).erase S →
    2 ≤ ((DirectWitnesses G c X S).filter (fun w =>
      G.degree w = 2 * inaccCount G c S + 1 ∧
      ∀ U ∈ ((accClasses G c S).erase S).erase X,
        ∀ w' ∈ DirectWitnesses G c U S, ¬ G.Adj w w')).card

abbrev SoleRule (G : SimpleGraph V) [DecidableRel G.Adj] (r s : ℕ) :=
  ∀ c S L P, HasMaxAccess G r s c S L →
    3 ≤ accCount G c S → P ∈ (accClasses G c S).erase S →
    (∀ U ∈ ((accClasses G c S).erase S).erase P, ¬ MoveArc G c U S) →
    ∀ U ∈ ((accClasses G c S).erase S).erase P,
      2 ≤ ((DirectWitnesses G c U P).filter (fun w =>
        G.degree w = 2 * inaccCount G c S + 2)).card

lemma std_cost (G : SimpleGraph V) [DecidableRel G.Adj] (hb : 2 ≤ b) :
    IsCostFn b (stdReserveCost G b) :=
  ⟨fun _ d => costFn_nonneg false hb d, fun _ _ _ h => costFn_mono false hb h,
   fun _ _ h => costFn_eq_zero_of_le_b_add_one false hb h⟩

/-- The short name varies in the outer optimization. -/
structure Best (G : SimpleGraph V) [DecidableRel G.Adj] (s b : ℕ)
    (F : Finset (Fin r)) (X : Fin r) (y : V) (c : V → Fin r) (S L : Fin r) : Prop where
  mem : PairedFamily G r s F X y c S L
  first : ∀ g P U, PairedFamily G r s F X y g P U →
    Phi G (stdReserveCost G b) c S X ≤ Phi G (stdReserveCost G b) g P X
  second : ∀ g P U, PairedFamily G r s F X y g P U →
    Phi G (stdReserveCost G b) g P X = Phi G (stdReserveCost G b) c S X →
    largePayerCount G r g P ≤ largePayerCount G r c S
  third : ∀ g P U, PairedFamily G r s F X y g P U →
    Phi G (stdReserveCost G b) g P X = Phi G (stdReserveCost G b) c S X →
    largePayerCount G r g P = largePayerCount G r c S →
    excBicliqueCount G c S ≤ excBicliqueCount G g P

theorem select_best (h : IsPairedConfig G r s c S L y)
    (hx : X ∈ (accClasses G c S).erase S) :
    ∃ g P U, accClasses G g P = accClasses G c S ∧ inaccCount G g P = inaccCount G c S ∧
      Best G s (inaccCount G g P) (accClasses G g P) X y g P U := by
  let B := inaccCount G c S
  let names := accClasses G c S
  let f := stdReserveCost G B
  let Z : Finset ((V → Fin r) × Fin r × Fin r) := Finset.univ.filter
    (fun i => PairedFamily G r s names X y i.1 i.2.1 i.2.2)
  have ne : Z.Nonempty := ⟨(c,S,L),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,rfl,hx⟩⟩
  let cost := fun i : (V → Fin r) × Fin r × Fin r => Phi G f i.1 i.2.1 X
  let num := fun i : (V → Fin r) × Fin r × Fin r => largePayerCount G r i.1 i.2.1
  obtain ⟨i,hi,mi⟩ := Finset.exists_min_image Z cost ne
  let Z' := Z.filter (fun j => cost j = cost i)
  obtain ⟨j,hj,mj⟩ := Finset.exists_max_image Z' num ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  let Z'' := Z'.filter (fun k => num k = num j)
  obtain ⟨k,hk,mk⟩ := Finset.exists_min_image Z'' (fun k => excBicliqueCount G k.1 k.2.1)
    ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
  have hnum : num k = num j := (Finset.mem_filter.mp hk).2
  have hz : k ∈ Z' := (Finset.mem_filter.mp hk).1
  have he : cost k = cost i := (Finset.mem_filter.mp hz).2
  have hm : PairedFamily G r s names X y k.1 k.2.1 k.2.2 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
  have eq : inaccCount G k.1 k.2.1 = B := by
    unfold B inaccCount inaccClasses
    rw [hm.2.1]
  refine ⟨k.1,k.2.1,k.2.2,hm.2.1,eq,?_⟩
  rw [eq,hm.2.1]
  refine ⟨hm,?_,?_,?_⟩
  · intro a p l ha
    exact he.le.trans (mi (a,p,l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
  · intro a p l ha hp
    rw [show largePayerCount G r k.1 k.2.1 = num j from hnum]
    exact mj (a,p,l) (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,hp.trans he⟩)
  · intro a p l ha hp hn
    exact mk (a,p,l) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,hp.trans he⟩,hn.trans hnum⟩)

lemma all_direct (h : HasMaxAccess G r s c S L)
    (arcs : ∀ i ∈ (accClasses G c S).erase S, MoveArc G c i S) :
    IsOpenColoring G r s c S L := by
  refine ⟨h,?_⟩
  have sub : (accClasses G c S).erase S ⊆
      ((accClasses G c S).erase S).filter (fun i => MoveArc G c i S) :=
    @fun i hi => Finset.mem_filter.mpr ⟨hi,arcs i hi⟩
  refine le_trans (min_le_right _ _) (le_trans ?_ (Finset.card_le_card sub))
  unfold accCount
  have := Finset.card_erase_add_one (mem_accClasses_self G c S)
  omega

lemma direct_arc (ne : U ≠ S) (h : 0 < (DirectWitnesses G c U S).card) :
    MoveArc G c U S := by
  obtain ⟨w,hw⟩ := Finset.card_pos.mp h
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hw
  exact ⟨w,ne,memC.mp h1,h2⟩

lemma paired_target (m : IsMinCounterexample r s G) (term : TerminalRule G r s)
    (h : IsPairedConfig G r s c S L y) (hx : X ∈ (accClasses G c S).erase S) :
    IsTargetClass G c S X :=
  Or.inr ⟨accCount_ge_two m h.1.1,term _ _ _ _ h.1 hx⟩

lemma witness_movable (hu : U ∈ (accClasses G c S).erase S)
    (hw : w ∈ DirectWitnesses G c U S) : IsMovable G c S w := by
  obtain ⟨hm,miss⟩ := Finset.mem_filter.mp hw
  rw [IsMovable,memC.mp hm]
  exact ⟨(Finset.mem_erase.mp hu).2,S,mem_accClasses_self G c S,
    Ne.symm (Finset.mem_erase.mp hu).1,miss⟩

lemma exchange_paired (m : IsMinCounterexample r s G) (term : TerminalRule G r s)
    (h : IsPairedConfig G r s c S L y) (hx : X ∈ (accClasses G c S).erase S)
    (hn : IsNearColoring G r s g S U) (e : IsCleanExchange G S X c g) :
    IsPairedConfig G r s g S U y ∧ accClasses G g S = accClasses G c S ∧
    colorClass g S = colorClass c S ∧ ∀ w ∈ G.neighborFinset y, g w = c w := by
  obtain ⟨eq,mx,_⟩ := exchange_access h.1.1 (paired_target m term h hx) hn e
  have fix := e.1 S (Finset.mem_erase.mpr
    ⟨Ne.symm (Finset.mem_erase.mp hx).1,mem_accClasses_self G c S⟩)
  have keep : ∀ w ∈ G.neighborFinset y, g w = c w := by
    intro w hw
    have ha : c w ∈ accClasses G c S := (Finset.mem_filter.mp (h.2.2.1 hw)).2
    by_cases cw : c w = X
    · have dw : w ∈ DirectWitnesses G c X S := by
        rw [← (h.2.2.2.2.2 _ hx).2]
        exact mem_N_in.mpr ⟨(G.mem_neighborFinset ..).mp hw,memC.mpr cw⟩
      exact (memC.mp (e.2.1 _ (memC.mpr cw) (witness_movable hx dw))).trans cw.symm
    exact memC.mp (by rw [e.1 _ (Finset.mem_erase.mpr ⟨cw,ha⟩)]; exact memC.mpr rfl)
  have same : ∀ i, N_in G (colorClass g i) y = N_in G (colorClass c i) y := by
    intro i
    ext w
    rw [mem_N_in,mem_N_in,memC,memC]
    exact and_congr_right fun a => by rw [keep w ((G.mem_neighborFinset ..).mpr a)]
  have pair : ∀ i ∈ (accClasses G g S).erase S, (DirectWitnesses G g i S).card = 2 ∧
      N_in G (colorClass g i) y = DirectWitnesses G g i S := by
    rw [eq]
    intro i hi
    have dw : DirectWitnesses G g i S = DirectWitnesses G c i S := by
      by_cases ix : i = X
      · subst i
        ext w
        unfold DirectWitnesses
        rw [fix,Finset.mem_filter,Finset.mem_filter]
        constructor
        · rintro ⟨hw,miss⟩
          refine ⟨?_,miss⟩
          by_contra no
          have hb := (e.2.2 _ (Finset.mem_sdiff.mpr ⟨hw,no⟩)).1
          exact (not_meets_iff_misses ..).mpr miss (Bset_meets_acc hb (mem_accClasses_self G c S))
        rintro ⟨hw,miss⟩
        exact ⟨e.2.1 _ hw (witness_movable hx (Finset.mem_filter.mpr ⟨hw,miss⟩)),miss⟩
      unfold DirectWitnesses
      rw [fix,e.1 i (Finset.mem_erase.mpr ⟨ix,(Finset.mem_erase.mp hi).2⟩)]
    rw [dw,same]; exact h.2.2.2.2.2 _ hi
  refine ⟨⟨all_direct mx (fun i hi => direct_arc (Finset.mem_erase.mp hi).1
    (by rw [(pair i hi).1]; decide)),?_,?_,?_,by rw [same]; exact h.2.2.2.2.1,pair⟩,
    eq,fix,keep⟩
  · have cy : c y ≠ X := fun a => memB.mp h.2.1 (by rw [a]; exact (Finset.mem_erase.mp hx).2)
    have gy : g y ≠ X := by
      intro gy
      obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (DirectWitnesses G c X S).card by
        rw [(h.2.2.2.2.2 _ hx).1]; decide)
      have ew := (mem_N_in.mp (by rw [(h.2.2.2.2.2 _ hx).2]; exact hw :
        w ∈ N_in G (colorClass c X) y)).1
      exact (e.2.2 _ (Finset.mem_sdiff.mpr ⟨memC.mpr gy,fun a => cy (memC.mp a)⟩)).2.2
        _ (Finset.mem_filter.mp hw).1 (witness_movable hx hw) ew
    exact (fixed_side eq e.1 gy cy).mpr h.2.1
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [eq,keep _ hw]; exact (Finset.mem_filter.mp (h.2.2.1 hw)).2⟩
  · intro w hw
    unfold inaccCount inaccClasses
    rw [eq]; exact h.2.2.2.1 w hw

lemma subfamily_clean (m : IsMinCounterexample r s G) (term : TerminalRule G r s)
    (h : PairedSubfamily G r s F S X y c c L) :
    CleanFamily G r s S X (PairedSubfamily G r s F S X y c) := by
  refine ⟨⟨c,L,h⟩,?_,?_⟩
  · intro a l ha
    exact ⟨ha.1.1.1,paired_target m term ha.1 (by rw [ha.2.1]; exact ha.2.2.1)⟩
  intro a l g j ha hn e
  obtain ⟨hp,eq,fix,keep⟩ := exchange_paired m term ha.1
    (by rw [ha.2.1]; exact ha.2.2.1) hn e
  exact ⟨hp,eq.trans ha.2.1,ha.2.2.1,fix.trans ha.2.2.2.1,
    fun w hw => (keep _ hw).trans (ha.2.2.2.2 _ hw)⟩

abbrev FixedOpt (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ)
    (c : V → Fin r) (S X : Fin r) (P : (V → Fin r) → Fin r → Prop) : Prop :=
  let f := stdReserveCost G b
  (∀ a j, P a j → Phi G f c S X ≤ Phi G f a S X) ∧
  (∀ a j, P a j → Phi G f a S X = Phi G f c S X →
    largePayerCount G r a S ≤ largePayerCount G r c S) ∧
  (∀ a j, P a j → Phi G f a S X = Phi G f c S X →
    largePayerCount G r a S = largePayerCount G r c S →
    excBicliqueCount G c S ≤ excBicliqueCount G a S)

theorem Best.restrict (k : Best G s b F X y c S L) :
    PairedSubfamily G r s F S X y c c L ∧
    FixedOpt G b c S X (PairedSubfamily G r s F S X y c) := by
  have sub : ∀ a j, PairedSubfamily G r s F S X y c a j → PairedFamily G r s F X y a S j :=
    fun _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  exact ⟨⟨k.mem.1,k.mem.2.1,k.mem.2.2,rfl,fun _ _ => rfl⟩,
    fun a j h => k.first a S j (sub _ _ h),fun a j h => k.second a S j (sub _ _ h),
    fun a j h => k.third a S j (sub _ _ h)⟩

theorem Best.clean (k : Best G s (inaccCount G c S) F X y c S L)
    (m : IsMinCounterexample r s G) (term : TerminalRule G r s) : IsClean G c S := by
  obtain ⟨h,hp,hl,he⟩ := k.restrict
  have hb := inaccCount_ge_two m h.1.1.1.1
  exact clean_of_lex_minimizer m (subfamily_clean m term h) h hb (std_cost G hb) hp hl he

/-- Data used before and after changing the assignment on the reserve. -/
structure Base (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (c : V → Fin r)
    (S L : Fin r) (y : V) : Prop where
  minimal : IsMinCounterexample r s G
  paired : IsPairedConfig G r s c S L y
  clean : IsClean G c S

lemma Base.maximum (k : Base G s c S L y) : HasMaxAccess G r s c S L := k.paired.1.1

lemma Base.two (k : Base G s c S L y) : 2 ≤ inaccCount G c S :=
  inaccCount_ge_two k.minimal k.maximum.1

lemma Base.many (k : Base G s c S L y) : 2 ≤ accCount G c S :=
  accCount_ge_two k.minimal k.maximum

lemma Base.not_l (k : Base G s c S L y) (hi : U ∈ accClasses G c S) : U ≠ L :=
  fun eq => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses k.maximum.1 k.minimal.hfail)).2 (eq ▸ hi)

lemma Base.name (k : Base G s c S L y) (hw : w ∈ G.neighborFinset y) :
    c w ∈ accClasses G c S := (Finset.mem_filter.mp (k.paired.2.2.1 hw)).2

lemma Base.deg (k : Base G s c S L y) (hw : w ∈ G.neighborFinset y) :
    G.degree w = 2 * inaccCount G c S + 1 := k.paired.2.2.2.1 w hw

lemma Base.pair (k : Base G s c S L y) (hi : U ∈ (accClasses G c S).erase S) :
    (DirectWitnesses G c U S).card = 2 ∧
    N_in G (colorClass c U) y = DirectWitnesses G c U S := k.paired.2.2.2.2.2 U hi

lemma Base.direct (k : Base G s c S L y) (hw : w ∈ G.neighborFinset y)
    (hi : U ∈ (accClasses G c S).erase S) (cw : c w = U) : w ∈ DirectWitnesses G c U S := by
  rw [← (k.pair hi).2]
  exact mem_N_in.mpr ⟨(G.mem_neighborFinset ..).mp hw,memC.mpr cw⟩

lemma Base.inW (k : Base G s c S L y) (hi : U ∈ (accClasses G c S).erase S)
    (hw : w ∈ DirectWitnesses G c U S) : w ∈ G.neighborFinset y := by
  rw [← (k.pair hi).2] at hw
  exact (Finset.filter_subset _ _) hw

private lemma iso_balance {α β : Type} [Fintype α] [i : Fintype β]
    {M : SimpleGraph α} {N : SimpleGraph β} (e : M ≃g N) {j : Fintype β}
    (h : @EquitablyColorableFin β j N b) : EquitablyColorableFin M b := by
  have eq : j = i := Subsingleton.elim _ _
  subst eq
  exact equitablyColorableFin_of_iso e h

section Balance

variable {H : SimpleGraph V} [DecidableRel H.Adj]

lemma delete_balance (m : IsMinCounterexample r s G) (hb : 2 ≤ b) (br : b < r)
    (sz : D.card = b*q+1) (ore : HasOreDegreeLe (H.induce (D : Set V)) (2*b))
    (col : (H.induce (D : Set V)).Colorable b) (cl : CleanOn H D b) (hv : v ∈ D) :
    EquitablyColorableFin (H.induce (D.erase v : Set V)) b := by
  have h := balance_delete_from_clean m (H.induce (D : Set V)) hb br
    (q := q) (by simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact sz)
    ore col cl ⟨v,hv⟩
  let e : H.induce (D.erase v : Set V) ≃g
      (H.induce (D : Set V)).induce {a : (D : Set V) | a ≠ ⟨v,hv⟩} :=
    { toFun := fun a => ⟨⟨a.1,(Finset.mem_erase.mp a.2).2⟩,
        fun he => (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val he)⟩
      invFun := fun a => ⟨a.1.1,Finset.mem_erase.mpr ⟨fun he => a.2 (Subtype.ext he),a.1.2⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  exact iso_balance e h

end Balance

lemma Base.delete (k : Base G s c S L y) (hv : v ∈ Bset G c S) :
    EquitablyColorableFin (G.induce ((Bset G c S).erase v : Set V)) (inaccCount G c S) := by
  have br : inaccCount G c S < r := by
    have := k.many
    have := accCount_add_inaccCount G c S
    omega
  refine delete_balance k.minimal k.two br (card_Aset_and_Bset k.maximum.1 k.minimal.hfail).2
    (ore_Bset k.minimal.hadm.1 c S) ?_ k.clean hv
  let e : inaccClasses G c S ≃ Fin (inaccCount G c S) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  refine ⟨Coloring.mk (fun z : (Bset G c S : Set V) => e ⟨c z.1,(Finset.mem_filter.mp z.2).2⟩) ?_⟩
  intro a z edge eq
  exact k.maximum.1.2.1 _ _ edge (congrArg Subtype.val (e.injective eq))

/-- A trial need only preserve the original payer side, not maximum access. -/
structure Trial (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (c : V → Fin r) (S L : Fin r) (g : V → Fin r) (P : Fin r) : Prop where
  near : IsNearColoring G r s g P L
  short : P ∈ accClasses G c S
  same : ∀ a, g a ∈ accClasses G c S ↔ c a ∈ accClasses G c S

lemma Base.start (k : Base G s c S L y) : Trial G s c S L c S :=
  ⟨k.maximum.1,mem_accClasses_self G c S,fun _ => Iff.rfl⟩

lemma Trial.send (h : Trial G s c S L g P) (k : Base G s c S L y)
    (hu : U ∈ accClasses G c S) (hw : g w = U) (miss : Misses G (colorClass g P) w) :
    Trial G s c S L (shiftOne g P w) U := by
  refine ⟨slide h.near (k.not_l hu) (memC.mpr hw) miss,hu,fun a => ?_⟩
  by_cases eq : a = w
  · subst a
    rw [shiftOne,Function.update_self]
    exact iff_of_true h.short ((h.same w).mp (by rw [hw]; exact hu))
  rw [shiftOne,Function.update_of_ne eq,h.same]

lemma Trial.blocked (h : Trial G s c S L g P) (k : Base G s c S L y)
    (hv : v ∈ Bset G c S) (miss : Misses G (colorClass g P) v) : False := by
  let D := (Bset G c S).erase v
  let Z := Finset.univ \ D
  have nv : v ∉ Z.erase v := fun a => (Finset.mem_erase.mp a).1 rfl
  have gv : g v ∉ accClasses G c S := fun ha => memB.mp hv ((h.same v).mp ha)
  have eq : ∀ a, a ∈ Z.erase v ↔ a ≠ v ∧ g a ∈ accClasses G c S := by
    intro a
    simp only [Z,D,Finset.mem_erase,Finset.mem_sdiff,Finset.mem_univ,true_and,memB,h.same]
    by_cases av : a = v <;> simp [av]
  have sub : ∀ i ∈ accClasses G c S, (Z.erase v).filter (fun a => g a = i) = colorClass g i := by
    intro i hi
    ext a
    rw [Finset.mem_filter,eq,memC]
    exact ⟨And.right,fun e => ⟨⟨fun av => gv (by rw [← av,e]; exact hi),
      by rw [e]; exact hi⟩,e⟩⟩
  have vz : v ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun a => (Finset.mem_erase.mp a).1 rfl⟩
  have size : D.card = inaccCount G c S * s := by
    have := Finset.card_erase_add_one hv
    have := (card_Aset_and_Bset k.maximum.1 k.minimal.hfail).2
    unfold D; omega
  let f' := shiftOne g P v
  have same : ∀ a ∈ Z.erase v, f' a = g a :=
    fun _ ha => by unfold f' shiftOne; rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
  have fv : f' v = P := by simp [f',shiftOne]
  have proper := shiftOne_proper h.near.2.1 (i := g v) (j := P) (w := v)
    ⟨fun e => gv (e.symm ▸ h.short),rfl,miss⟩
  apply k.minimal.hfail
  refine TermState.equal_coloring_of_split (c₀ := c) (iS := S) (S_rem := D) size (k.delete hv) (fun a => f' a.1)
    (fun a z => proper a.1 z.1) (fun a => ?_) (fun i hi => ?_)
  · by_cases av : a.1 = v
    · rw [av,fv]; exact h.short
    rw [same _ (Finset.mem_erase.mpr ⟨av,a.2⟩)]
    exact ((eq _).mp (Finset.mem_erase.mpr ⟨av,a.2⟩)).2
  · have restrict : (Finset.univ.filter (fun a : Z => f' a.1 = i)).card = tally Z f' i := by
      refine Finset.card_bij (fun a _ => a.1)
        (fun a ha => Finset.mem_filter.mpr ⟨a.2,(Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ he => Subtype.ext he) ?_
      intro z hz
      exact ⟨⟨z,(Finset.mem_filter.mp hz).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩,rfl⟩
    rw [restrict]
    have ht := tally_insert nv f' i
    rw [Finset.insert_erase vz,tally_congr same,fv] at ht
    rw [ht]
    unfold tally
    rw [sub i hi]
    by_cases pi : P = i
    · subst i; simpa using h.near.2.2.1
    simpa [pi] using h.near.2.2.2.2 i (Ne.symm pi) (k.not_l hi)

/-! ## Moving a witness and freeing the reserve -/

lemma same_access (k : Base G s c S L y) (hn : IsNearColoring G r s g P U)
    (reach : ∀ i ∈ accClasses G c S, Reaches G g i P) :
    accClasses G g P = accClasses G c S ∧ HasMaxAccess G r s g P U := by
  have sub : accClasses G c S ⊆ accClasses G g P :=
    @fun i hi => (mem_accClasses_iff ..).mpr (reach i hi)
  have eq := (Finset.eq_of_subset_of_card_le sub (k.maximum.2 _ _ _ hn)).symm
  have cnt : accCount G g P = accCount G c S := by unfold accCount; rw [eq]
  exact ⟨eq,hn,fun a i j h => by rw [cnt]; exact k.maximum.2 a i j h⟩

lemma separated (k : Base G s c S L y) (op : OpenRule G r s)
    (hi : U ∈ (accClasses G c S).erase S) (hw : w ∈ DirectWitnesses G c U S)
    (hj : Y ∈ ((accClasses G c S).erase S).erase U)
    (hz : z ∈ DirectWitnesses G c Y S) : ¬ G.Adj w z := by
  have le := op _ _ _ _ k.paired.1 hi
  have eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    ((k.pair hi).1.le.trans le)
  rw [← eq] at hw
  exact (Finset.mem_filter.mp hw).2.2 Y hj z hz

lemma Base.shift_open (k : Base G s c S L y) (op : OpenRule G r s) (sole : SoleRule G r s)
    (hi : U ∈ (accClasses G c S).erase S) (hw : w ∈ DirectWitnesses G c U S) :
    accClasses G (shiftOne c S w) U = accClasses G c S ∧
    IsOpenColoring G r s (shiftOne c S w) U L := by
  let a := shiftOne c S w
  obtain ⟨us,ua⟩ := Finset.mem_erase.mp hi
  obtain ⟨wc,miss⟩ := Finset.mem_filter.mp hw
  have cw := memC.mp wc
  have src : colorClass a U = (colorClass c U).erase w := shiftOne_colorClass_source _ us
  have dst : colorClass a S = insert w (colorClass c S) := shiftOne_colorClass_target _
  have oth : ∀ i, i ≠ U → i ≠ S → colorClass a i = colorClass c i :=
    fun _ iu iS => shiftOne_colorClass_other c cw iu iS
  have back : MoveArc G a S U := by
    refine ⟨w,Ne.symm us,by simp [a,shiftOne],?_⟩
    rw [src]
    exact fun _ h e => k.maximum.1.2.1 _ _ e
      (cw.trans (memC.mp (Finset.mem_erase.mp h).2).symm)
  have reach : ∀ i ∈ accClasses G c S, Reaches G a i U := by
    intro i ha
    have rs := reachesIn_step (Finset.mem_univ _) (Finset.mem_univ _) back
    by_cases iu : i = U
    · subst i; exact reachesIn_refl (Finset.mem_univ _)
    by_cases iS : i = S
    · subst i; exact rs
    have fi := Finset.mem_erase.mpr ⟨iS,ha⟩
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (DirectWitnesses G c i S).card by
      rw [(k.pair fi).1]; decide)
    obtain ⟨vc,vm⟩ := Finset.mem_filter.mp hv
    refine into (Finset.mem_univ _) ⟨v,iS,memC.mp ?_,?_⟩ rs
    · rw [oth i iu iS]
      exact vc
    rw [dst]
    intro z hz e
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact separated k op hi hw (Finset.mem_erase.mpr ⟨iu,fi⟩) hv e.symm
    exact vm z hz e
  obtain ⟨eq,mx⟩ := same_access k (k.start.send k ua cw miss).near reach
  have hs : S ∈ (accClasses G a U).erase U := by
    rw [eq]; exact Finset.mem_erase.mpr ⟨Ne.symm us,mem_accClasses_self G c S⟩
  let donors := ((accClasses G a U).erase U).filter (fun i => MoveArc G a i U)
  have sd : S ∈ donors := Finset.mem_filter.mpr ⟨hs,back⟩
  refine ⟨eq,mx,?_⟩
  by_contra hn
  have hlt : donors.card < min 2 (accCount G a U - 1) := lt_of_not_ge hn
  have := Finset.card_pos.mpr (show donors.Nonempty from ⟨S,sd⟩)
  have ge : 3 ≤ accCount G a U := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    omega
  have one : donors.card ≤ 1 := by
    have := lt_of_lt_of_le hlt (min_le_left _ _)
    omega
  have alone : ∀ i ∈ ((accClasses G a U).erase U).erase S, ¬ MoveArc G a i U := by
    intro i hui arc
    obtain ⟨ne,hf⟩ := Finset.mem_erase.mp hui
    exact ne (Finset.card_le_one.mp one i
      (Finset.mem_filter.mpr ⟨hf,arc⟩) S sd)
  have cnt : 0 < (((accClasses G a U).erase U).erase S).card := by
    have := Finset.card_erase_add_one hs
    have := Finset.card_erase_add_one (mem_accClasses_self G a U)
    unfold accCount at ge
    omega
  obtain ⟨i,hui⟩ := Finset.card_pos.mp cnt
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (sole _ _ _ _ mx ge hs alone i hui))
  obtain ⟨dz,deg⟩ := Finset.mem_filter.mp hz
  obtain ⟨zc,zm⟩ := Finset.mem_filter.mp dz
  obtain ⟨iS,hu⟩ := Finset.mem_erase.mp hui
  obtain ⟨iu,ha⟩ := Finset.mem_erase.mp hu
  rw [eq] at ha
  rw [oth i iu iS] at zc
  rw [dst] at zm
  have zw := k.inW (Finset.mem_erase.mpr ⟨iS,ha⟩) (Finset.mem_filter.mpr
    ⟨zc,fun j hj => zm j (Finset.mem_insert.mpr (Or.inr hj))⟩)
  have e : inaccCount G a U = inaccCount G c S := by
    unfold inaccCount inaccClasses; rw [eq]
  rw [e,k.deg zw] at deg
  omega

/-- Move the second witness to the current vacancy and delete y. -/
lemma Trial.last (h : Trial G s c S L g S) (k : Base G s c S L y)
    (hu : U ∈ accClasses G c S) (us : U ≠ S)
    (gt : g t = U) (mt : Misses G (colorClass g S) t)
    (one : ∀ i ∈ colorClass g U, G.Adj y i → i = t) : False := by
  apply (h.send k hu gt mt).blocked k k.paired.2.1
  rw [shiftOne_colorClass_source g us]
  intro i hi e
  exact (Finset.mem_erase.mp hi).1 (one _ (Finset.mem_erase.mp hi).2 e)

/-- If a witness z to the new vacancy U misses y, insert z and send the
remaining member t of the pair to S. For an outside donor first move u out of S. -/
lemma Base.must_see (k : Base G s c S L y)
    (hi : U ∈ (accClasses G c S).erase S) (hw : w ∈ DirectWitnesses G c U S)
    (hj : Y ∈ (accClasses G c S).erase U) (hz : z ∈ DirectWitnesses G (shiftOne c S w) Y U)
    (spare : Y ≠ S → ∃ u ∈ colorClass c S, G.Adj y u ∧ Misses G (colorClass c Y) u) :
    G.Adj y z := by
  by_contra ny
  let a := shiftOne c S w
  let d := shiftOne a U z
  obtain ⟨us,ua⟩ := Finset.mem_erase.mp hi
  obtain ⟨ju,ja⟩ := Finset.mem_erase.mp hj
  obtain ⟨wc,wm⟩ := Finset.mem_filter.mp hw
  obtain ⟨zc,zm⟩ := Finset.mem_filter.mp hz
  have cw := memC.mp wc
  have az : a z = Y := memC.mp zc
  have trial : Trial G s c S L d Y := (k.start.send k ua cw wm).send k ja az zm
  have du : colorClass d U = insert z ((colorClass c U).erase w) := by
    unfold d a; rw [shiftOne_colorClass_target,shiftOne_colorClass_source c us]
  have two : degIn G (colorClass c U) y = 2 := by rw [degIn,(k.pair hi).2,(k.pair hi).1]
  obtain ⟨t,tc,yt,tw⟩ := next_neighbor two.ge w
  have yw := (G.mem_neighborFinset ..).mp (k.inW hi hw)
  have sole : ∀ i ∈ colorClass d U, G.Adj y i → i = t := by
    rw [du]
    intro i hei e
    rcases Finset.mem_insert.mp hei with rfl | he
    · exact (ny e).elim
    exact (two_cover two.le tc yt wc yw tw _ (Finset.mem_erase.mp he).2 e).resolve_right
      (Finset.mem_erase.mp he).1
  have dt : d t = U := memC.mp (by
    rw [du]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨tw,tc⟩)))
  have mt : Misses G (colorClass a S) t := by
    unfold a; rw [shiftOne_colorClass_target]
    intro i hei e
    rcases Finset.mem_insert.mp hei with rfl | he
    · exact k.maximum.1.2.1 _ _ e ((memC.mp tc).trans cw.symm)
    exact (Finset.mem_filter.mp (k.direct ((G.mem_neighborFinset ..).mpr yt) hi
      (memC.mp tc))).2 i he e
  by_cases js : Y = S
  · subst js
    refine trial.last k ua us dt ?_ sole
    unfold d; rw [shiftOne_colorClass_source a (Ne.symm us)]
    exact fun _ he => mt _ (Finset.mem_erase.mp he).2
  obtain ⟨u,uc,_,mu⟩ := spare js
  have ds : colorClass d S = colorClass a S :=
    shiftOne_colorClass_other a az (Ne.symm js) (Ne.symm us)
  have cu : d u = S := memC.mp (by
    rw [ds]; unfold a; rw [shiftOne_colorClass_target]; exact Finset.mem_insert.mpr (Or.inr uc))
  have md : Misses G (colorClass d Y) u := by
    unfold d a
    rw [shiftOne_colorClass_source _ ju,shiftOne_colorClass_other _ cw ju js]
    exact fun _ h => mu _ (Finset.mem_erase.mp h).2
  have fix : colorClass (shiftOne d Y u) U = colorClass d U :=
    shiftOne_colorClass_other _ cu us (Ne.symm ju)
  refine (trial.send k (mem_accClasses_self G c S) cu md).last k ua us (t := t) ?_ ?_ ?_
  · exact memC.mp (by rw [fix]; exact memC.mpr dt)
  · rw [shiftOne_colorClass_source _ (Ne.symm js),ds]
    exact fun _ he => mt _ (Finset.mem_erase.mp he).2
  · rw [fix]; exact sole

lemma Base.back_miss (k : Base G s c S L y) (op : OpenRule G r s) (sole : SoleRule G r s)
    (hi : U ∈ (accClasses G c S).erase S) (hw : w ∈ DirectWitnesses G c U S)
    (hj : Y ∈ (accClasses G c S).erase U)
    (spare : Y ≠ S → ∃ u ∈ colorClass c S, G.Adj y u ∧ Misses G (colorClass c Y) u)
    (hv : v ∈ G.neighborFinset y) (cv : c v = Y) :
    Misses G ((colorClass c U).erase w) v := by
  let a := shiftOne c S w
  obtain ⟨eq,ho⟩ := k.shift_open op sole hi hw
  have hy : Y ∈ (accClasses G a U).erase U := by rw [eq]; exact hj
  have le : 2 ≤ (DirectWitnesses G a Y U).card :=
    (op _ _ _ _ ho hy).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have sub : DirectWitnesses G a Y U ⊆ N_in G (colorClass a Y) y := by
    intro z hz
    exact mem_N_in.mpr ⟨k.must_see hi hw hj hz spare,(Finset.mem_filter.mp hz).1⟩
  have us := (Finset.mem_erase.mp hi).1
  have cw := memC.mp (Finset.mem_filter.mp hw).1
  have size : (N_in G (colorClass a Y) y).card ≤ 2 := by
    unfold a
    by_cases js : Y = S
    · rw [js, shiftOne_colorClass_target]
      have bnd := add_deg (H := G) (colorClass c S) w y
      unfold degIn at bnd
      rw [k.paired.2.2.2.2.1] at bnd
      exact bnd
    have jy := Finset.mem_erase.mpr ⟨js,(Finset.mem_erase.mp hj).2⟩
    rw [shiftOne_colorClass_other _ cw (Finset.mem_erase.mp hj).1 js,
      (k.pair jy).2]
    exact (k.pair jy).1.le
  have av : a v = Y := by
    have ne : v ≠ w := fun e => (Finset.mem_erase.mp hj).1
      (cv.symm.trans ((congrArg c e).trans cw))
    unfold a shiftOne; rw [Function.update_of_ne ne,cv]
  have dz : v ∈ DirectWitnesses G a Y U := by
    rw [Finset.eq_of_subset_of_card_le sub (size.trans le)]
    exact mem_N_in.mpr ⟨(G.mem_neighborFinset ..).mp hv,memC.mpr av⟩
  rw [← shiftOne_colorClass_source c us]
  exact (Finset.mem_filter.mp dz).2

lemma Base.short_free (k : Base G s c S L y) (op : OpenRule G r s) (sole : SoleRule G r s)
    (hv : v ∈ G.neighborFinset y) (cv : c v = S) (ha : U ∈ accClasses G c S) :
    Misses G (colorClass c U) v := by
  by_cases us : U = S
  · subst U; exact fun _ h e => k.maximum.1.2.1 _ _ e (cv.trans (memC.mp h).symm)
  have hi := Finset.mem_erase.mpr ⟨us,ha⟩
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (DirectWitnesses G c U S).card by
    rw [(k.pair hi).1]; decide)
  have hm := k.back_miss op sole hi hw (Finset.mem_erase.mpr
    ⟨Ne.symm us,mem_accClasses_self G c S⟩) (fun ne => (ne rfl).elim) hv cv
  intro z hz e
  by_cases zw : z = w
  · subst z; exact (Finset.mem_filter.mp hw).2 _ (memC.mpr cv) e.symm
  exact hm z (Finset.mem_erase.mpr ⟨zw,hz⟩) e

/-- Lemma 13.1. The reserve is independent and has no edges to any core. -/
theorem free (k : Base G s c S L y) (op : OpenRule G r s) (sole : SoleRule G r s) :
    ∀ v ∈ G.neighborFinset y, G.neighborFinset v ⊆ Bset G c S := by
  intro v hv z hz
  have e := (G.mem_neighborFinset ..).mp hz
  rw [memB]
  intro ha
  by_cases vs : c v = S
  · exact k.short_free op sole hv vs ha _ (memC.mpr rfl) e
  have vi := Finset.mem_erase.mpr ⟨vs,k.name hv⟩
  have dv := k.direct hv vi rfl
  by_cases zs : c z = S
  · exact (Finset.mem_filter.mp dv).2 _ (memC.mpr zs) e
  have zv : c z ≠ c v := k.maximum.1.2.1 _ _ e.symm
  have zi := Finset.mem_erase.mpr ⟨zs,ha⟩
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (DirectWitnesses G c (c z) S).card by
    rw [(k.pair zi).1]; decide)
  by_cases zw : z = w
  · subst w; exact separated k op vi dv (Finset.mem_erase.mpr ⟨zv,zi⟩) hw e
  have spare : c v ≠ S → ∃ u ∈ colorClass c S, G.Adj y u ∧ Misses G (colorClass c (c v)) u := by
    intro _
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (N_in G (colorClass c S) y).card by
      rw [k.paired.2.2.2.2.1]; decide)
    obtain ⟨yu,uc⟩ := mem_N_in.mp hu
    exact ⟨u,uc,yu,k.short_free op sole ((G.mem_neighborFinset ..).mpr yu) (memC.mp uc) (k.name hv)⟩
  exact k.back_miss op sole zi hw (Finset.mem_erase.mpr ⟨Ne.symm zv,k.name hv⟩)
    spare hv rfl z (Finset.mem_erase.mpr ⟨zw,memC.mpr rfl⟩) e

/-! ## Cores and the first shore -/

def core (c : V → Fin r) (W : Finset V) (i : Fin r) := colorClass c i \ W

def missing (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (S : Fin r) (W : Finset V) :=
  (Bset G c S).filter (fun v => ∃ i ∈ accClasses G c S, Misses G (core c W i) v)

lemma mem_core : v ∈ core c W U ↔ c v = U ∧ v ∉ W := by rw [core,Finset.mem_sdiff,memC]

lemma Base.other_contact (k : Base G s c S L y) (hi : U ∈ (accClasses G c S).erase S)
    (hv : v ∈ core c (G.neighborFinset y) U) : Meets G (colorClass c S) v := by
  by_contra hn
  obtain ⟨vc,nv⟩ := Finset.mem_sdiff.mp hv
  exact nv (k.inW hi (Finset.mem_filter.mpr ⟨vc,(not_meets_iff_misses ..).mp hn⟩))

lemma Base.inactive (k : Base G s c S L y) (hi : U ∈ (accClasses G c S).erase S)
    (hv : v ∈ core c (G.neighborFinset y) U)
    (lo : G.degree v - 2 * inaccCount G c S ≤ 1) :
    degIn G (Bset G c S) v ≤ 2 * inaccCount G c S := by
  have pos := (meets_iff_degIn_pos ..).mp (k.other_contact hi hv)
  have le := le_degree G (colorClass c S ∪ Bset G c S) v
  rw [degIn_union_disjoint G (CleanState.disj_X0_B0 (mem_accClasses_self G c S))] at le
  omega

/-- Equation (16). At most the two witnesses can contribute positive
inactive surplus. -/
theorem corebound (k : Base G s c S L y) (hx : X ∈ (accClasses G c S).erase S)
    (red : ExhaustiveReduction G s c S X)
    (hc : ∑ i ∈ red.F.filter (fun i => 2 ≤ G.degree i - 2 * inaccCount G c S),
      P_val false (inaccCount G c S) (G.degree i - 2 * inaccCount G c S)
        (G.degree i - 2 * inaccCount G c S) (degIn G (Bset G c S) i) ≤ 0) :
    ∀ i ∈ core c (G.neighborFinset y) X, degIn G (Bset G c S) i ≤ 2 * inaccCount G c S := by
  let b := inaccCount G c S
  let d := degIn G (Bset G c S)
  let K := fun i => G.degree i - 2*b
  let J := red.F.filter (fun i => K i ≤ 1)
  let M := J.filter (fun i => i ∈ G.neighborFinset y)
  have sub : M ⊆ J := Finset.filter_subset _ _
  have two : M.card ≤ 2 := by
    rw [← (k.pair hx).1]
    exact Finset.card_le_card @fun i hi => k.direct (Finset.mem_filter.mp hi).2 hx
      (memC.mp (red.hF_X (Finset.mem_filter.mp (sub hi)).1))
  have bound : ∑ i ∈ J, ((d i : ℤ) - 2 * (b : ℤ)) ≤ 2 := by
    rw [← Finset.sum_sdiff sub]
    have nonpos : ∑ i ∈ J \ M, ((d i : ℤ) - 2 * (b : ℤ)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      obtain ⟨ji,nm⟩ := Finset.mem_sdiff.mp hi
      have h := k.inactive hx (Finset.mem_sdiff.mpr
        ⟨red.hF_X (Finset.mem_filter.mp ji).1,fun h => nm (Finset.mem_filter.mpr ⟨ji,h⟩)⟩)
        (Finset.mem_filter.mp ji).2
      change d i ≤ 2*b at h
      omega
    have le : ∑ i ∈ M, ((d i : ℤ) - 2 * (b : ℤ)) ≤ ∑ _i ∈ M, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h : d i ≤ G.degree i := le_degree G (Bset G c S) i
      have h' : G.degree i = 2*b+1 := k.deg (Finset.mem_filter.mp hi).2
      omega
    rw [Finset.sum_const,nsmul_eq_mul,mul_one] at le
    omega
  have active := (surplus_full_runs k.two red.F K d red.hsurplus_int hc).2 bound
  intro i hi
  by_cases lo : K i ≤ 1
  · exact k.inactive hx hi lo
  by_contra hn
  have := k.two
  exact hn (active i (red.hge_b2_mem_F _ (Finset.mem_sdiff.mp hi).1 (by omega)) (by omega))

lemma tally_N (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) (c : V → Fin r) (i : Fin r) :
    tally (G.neighborFinset y) c i = (N_in G (colorClass c i) y).card := by
  unfold tally
  congr 1
  ext w
  rw [Finset.mem_filter,mem_N_in,memC,mem_neighborFinset]

lemma Base.reserve_size (k : Base G s c S L y) :
    (G.neighborFinset y).card + 1 = 2 * accCount G c S := by
  have eq := Finset.card_eq_sum_card_fiberwise (s := G.neighborFinset y) (f := c)
    (t := accClasses G c S) (fun _ hw => k.name hw)
  rw [eq,← Finset.add_sum_erase _ _ (mem_accClasses_self G c S)]
  have sz : ∀ i ∈ (accClasses G c S).erase S, tally (G.neighborFinset y) c i = 2 := by
    intro i hi; rw [tally_N,(k.pair hi).2,(k.pair hi).1]
  have e : tally (G.neighborFinset y) c S = 1 := (tally_N ..).trans k.paired.2.2.2.2.1
  change tally (G.neighborFinset y) c S +
    (∑ i ∈ (accClasses G c S).erase S, tally (G.neighborFinset y) c i) + 1 = _
  rw [e,Finset.sum_congr rfl sz,Finset.sum_const,smul_eq_mul]
  have := Finset.card_erase_add_one (mem_accClasses_self G c S)
  unfold accCount; omega

lemma Base.core_size (k : Base G s c S L y) (ha : U ∈ accClasses G c S) :
    (core c (G.neighborFinset y) U).card + 2 = s := by
  have sub : N_in G (colorClass c U) y ⊆ colorClass c U := @fun _ h => (mem_N_in.mp h).2
  have eq : core c (G.neighborFinset y) U = colorClass c U \ N_in G (colorClass c U) y := by
    ext z
    simp only [core,Finset.mem_sdiff,N_in,Finset.mem_filter]
    by_cases h : z ∈ colorClass c U <;> simp [h]
  rw [eq]
  have he := Finset.card_sdiff_add_card_eq_card sub
  by_cases us : U = S
  · subst U
    rw [k.paired.2.2.2.2.1] at he
    have := k.maximum.1.2.2.1
    omega
  have hi := Finset.mem_erase.mpr ⟨us,ha⟩
  have pairsize : (N_in G (colorClass c U) y).card = 2 := by
    rw [(k.pair hi).2,(k.pair hi).1]
  rw [pairsize,k.maximum.1.2.2.2.2 U us (k.not_l ha)] at he
  exact he

lemma Base.core_card (k : Base G s c S L y) (ha : U ∈ accClasses G c S) :
    (core c (G.neighborFinset y) U).card = s - 2 := by
  have := k.core_size ha
  omega

omit [Fintype V] in
lemma take_card (h : b ≤ T.card) : ∃ A ⊆ T, A.card = b := by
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

omit [Fintype V] in
/-- Fill prescribed slots by distributing a finite stock of vertices. -/
lemma distribute (n : Fin r → ℕ) (fallback : Fin r) (sz : W.card = ∑ i ∈ F, n i) :
    ∃ f : V → Fin r, (∀ w ∈ W, f w ∈ F) ∧ ∀ i ∈ F, tally W f i = n i := by
  induction F using Finset.induction_on generalizing W with
  | empty =>
    rw [Finset.sum_empty,Finset.card_eq_zero] at sz
    subst W
    exact ⟨fun _ => fallback,fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i F hi ih =>
    rw [Finset.sum_insert hi] at sz
    obtain ⟨A,sub,ha⟩ := take_card (T := W) (b := n i) (by omega)
    have sd := Finset.card_sdiff_add_card_eq_card sub
    obtain ⟨g,mem,eq⟩ := ih (W := W \ A) (by omega)
    refine ⟨patch A (fun _ => i) g,?_,?_⟩
    · intro w hw
      by_cases h : w ∈ A
      · rw [patch_in h]; exact Finset.mem_insert.mpr (Or.inl rfl)
      rw [patch_out h]
      exact Finset.mem_insert.mpr (Or.inr (mem w (Finset.mem_sdiff.mpr ⟨hw,h⟩)))
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · unfold tally
      rw [← ha]
      congr 1
      ext w
      rw [Finset.mem_filter]
      by_cases h : w ∈ A
      · rw [patch_in h]; exact iff_of_true ⟨sub h,rfl⟩ h
      rw [patch_out h]
      exact iff_of_false (fun he => hi (he.2 ▸ mem _ (Finset.mem_sdiff.mpr ⟨he.1,h⟩))) h
    rw [← eq j hj]
    unfold tally
    congr 1
    ext w
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_sdiff]
    by_cases h : w ∈ A
    · rw [patch_in h]
      exact iff_of_false (fun he => hi (he.2.symm ▸ hj)) (fun he => he.1.2 h)
    rw [patch_out h]
    exact ⟨fun he => ⟨⟨he.1,h⟩,he.2⟩,fun he => ⟨he.1.1,he.2⟩⟩

def slots (S i : Fin r) := if i = S then 1 else 2

lemma slots_sum (hs : S ∈ F) : (∑ i ∈ F, slots S i) + 1 = 2 * F.card := by
  have e : ∀ i ∈ F.erase S, slots S i = 2 :=
    fun _ hi => by simp [slots,(Finset.mem_erase.mp hi).1]
  rw [← Finset.add_sum_erase _ _ hs,Finset.sum_congr rfl e,Finset.sum_const,smul_eq_mul]
  have := Finset.card_erase_add_one hs
  have h : slots S S = 1 := by simp [slots]
  omega

/- T is the prescribed group on X. All other names take a pair, except
for the single place at P when P differs from X. -/
omit [Fintype V] in
lemma allocate (hp : P ∈ F) (hx : X ∈ F) (sz : W.card + 1 = 2*F.card)
    (sub : T ⊆ W) (ct : T.card = slots P X) :
    ∃ f : V → Fin r, (∀ w ∈ W, f w ∈ F) ∧
      (∀ i ∈ F, tally W f i = slots P i) ∧ W.filter (fun w => f w = X) = T := by
  have eq := slots_sum hp
  rw [← Finset.add_sum_erase _ _ hx] at eq
  have := Finset.card_sdiff_add_card_eq_card sub
  obtain ⟨g,mem,count⟩ := distribute (F := F.erase X) (W := W \ T) (slots P) X (by omega)
  let f := patch T (fun _ => X) g
  have incl : ∀ w ∈ W, f w ∈ F := by
    intro w hw
    by_cases h : w ∈ T
    · unfold f; rw [patch_in h]; exact hx
    unfold f; rw [patch_out h]
    exact (Finset.mem_erase.mp (mem _ (Finset.mem_sdiff.mpr ⟨hw,h⟩))).2
  have filt : W.filter (fun w => f w = X) = T := by
    ext w
    rw [Finset.mem_filter]
    by_cases h : w ∈ T
    · exact iff_of_true ⟨sub h,patch_in h⟩ h
    refine iff_of_false (fun he => ?_) h
    exact (Finset.mem_erase.mp (mem _ (Finset.mem_sdiff.mpr ⟨he.1,h⟩))).1
      ((patch_out h).symm.trans he.2)
  refine ⟨f,incl,fun i hi => ?_,filt⟩
  by_cases ix : i = X
  · subst i; unfold tally; rw [filt,ct]
  rw [← count i (Finset.mem_erase.mpr ⟨ix,hi⟩)]
  unfold tally
  congr 1
  ext w
  by_cases h : w ∈ T
  · exact iff_of_false (fun he => ix ((Finset.mem_filter.mp he).2.symm.trans (patch_in h)))
      (fun he => (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2 h)
  unfold f
  rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_sdiff,patch_out h]
  exact ⟨fun he => ⟨⟨he.1,h⟩,he.2⟩,fun he => ⟨he.1.1,he.2⟩⟩

structure FreeBase (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (c : V → Fin r)
    (S L : Fin r) (y : V) : Prop extends Base G s c S L y where
  free : ∀ w ∈ G.neighborFinset y, G.neighborFinset w ⊆ Bset G c S

lemma FreeBase.avoid (k : FreeBase G s c S L y) (hw : w ∈ G.neighborFinset y)
    (ha : c v ∈ accClasses G c S) : ¬ G.Adj w v :=
  fun e => memB.mp (k.free w hw ((G.mem_neighborFinset ..).mpr e)) ha

structure Placement (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (c : V → Fin r)
    (S L : Fin r) (y : V) (g : V → Fin r) (P : Fin r) : Prop extends Trial G s c S L g P where
  outside : ∀ z, z ∉ G.neighborFinset y → g z = c z
  counts : ∀ i ∈ accClasses G c S, tally (G.neighborFinset y) g i = slots P i

lemma Placement.classes (h : Placement G s c S L y g P) (i : Fin r) :
    colorClass g i = core c (G.neighborFinset y) i ∪
      (G.neighborFinset y).filter (fun w => g w = i) := by
  ext v
  rw [memC,Finset.mem_union,mem_core,Finset.mem_filter]
  by_cases hv : v ∈ G.neighborFinset y
  · simp [hv]
  simp [hv,h.outside _ hv]

lemma FreeBase.arrange (k : FreeBase G s c S L y) (hp : P ∈ accClasses G c S)
    (hx : X ∈ accClasses G c S) (sub : T ⊆ G.neighborFinset y) (ct : T.card = slots P X) :
    ∃ g, Placement G s c S L y g P ∧ colorClass g X = core c (G.neighborFinset y) X ∪ T := by
  obtain ⟨f,hf,num,tg⟩ := allocate hp hx k.toBase.reserve_size sub ct
  let W := G.neighborFinset y
  let a := patch W f c
  have fixed : ∀ v, v ∉ W → a v = c v := fun _ hv => patch_out hv
  have onW : ∀ w ∈ W, a w = f w := fun _ hw => patch_in hw
  have same : ∀ z, a z ∈ accClasses G c S ↔ c z ∈ accClasses G c S := by
    intro z
    by_cases hz : z ∈ W
    · rw [onW _ hz]; exact iff_of_true (hf _ hz) (k.toBase.name hz)
    rw [fixed _ hz]
  have prop : IsProper G a := by
    intro i j e eq
    by_cases iw : i ∈ W
    · refine k.avoid iw ?_ e
      rw [← same,← eq,onW _ iw]
      exact hf _ iw
    by_cases jw : j ∈ W
    · refine k.avoid jw ?_ e.symm
      rw [← same,eq,onW _ jw]
      exact hf _ jw
    rw [fixed _ iw,fixed _ jw] at eq
    exact k.toBase.maximum.1.2.1 _ _ e eq
  have cl : ∀ i, colorClass a i = core c W i ∪ W.filter (fun z => f z = i) := by
    intro i
    ext v
    rw [memC,Finset.mem_union,mem_core,Finset.mem_filter]
    by_cases hv : v ∈ W
    · simp [hv,onW _ hv]
    simp [hv,fixed _ hv]
  have cnt : ∀ i ∈ accClasses G c S, (colorClass a i).card + 2 = s + slots P i := by
    intro i hi
    have dis : Disjoint (core c W i) (W.filter (fun z => f z = i)) :=
      Finset.disjoint_left.mpr @fun _ h h' => (mem_core.mp h).2 (Finset.mem_filter.mp h').1
    rw [cl,Finset.card_union_of_disjoint dis]
    have h : (core c W i).card + 2 = s := k.toBase.core_size hi
    change (core c W i).card + tally W f i + 2 = _
    rw [num i hi]; omega
  have other : ∀ i, i ∉ accClasses G c S → colorClass a i = colorClass c i := by
    intro i hi
    ext v
    rw [memC,memC]
    by_cases hv : v ∈ W
    · rw [onW _ hv]
      exact iff_of_false (fun h => hi (h ▸ hf _ hv)) (fun h => hi (h ▸ k.toBase.name hv))
    rw [fixed _ hv]
  have hn : IsNearColoring G r s a P L := by
    refine ⟨k.toBase.not_l hp,prop,?_,?_,?_⟩
    · have h := cnt P hp
      simp [slots] at h
      omega
    · rw [other L (fun h => k.toBase.not_l h rfl)]
      exact k.toBase.maximum.1.2.2.2.1
    intro i ip il
    by_cases hi : i ∈ accClasses G c S
    · have h := cnt i hi
      simp [slots,ip] at h
      omega
    rw [other _ hi]
    exact k.toBase.maximum.1.2.2.2.2 i
      (fun e => hi (e.symm ▸ mem_accClasses_self G c S)) il
  exact ⟨a,⟨⟨hn,hp,same⟩,fixed,fun i hi => (tally_congr onW i).trans (num _ hi)⟩,
    by rw [cl,tg]⟩

lemma FreeBase.sees (k : FreeBase G s c S L y)
    (hv : v ∈ missing G c S (G.neighborFinset y)) :
    G.neighborFinset y ⊆ G.neighborFinset v := by
  obtain ⟨vb,i,hi,miss⟩ := Finset.mem_filter.mp hv
  intro w hw
  by_contra no
  obtain ⟨g,hg,gi⟩ := k.arrange hi hi (Finset.singleton_subset_iff.mpr hw)
    (by simp [slots])
  apply hg.toTrial.blocked k.toBase vb
  rw [gi]
  intro z hz e
  rcases Finset.mem_union.mp hz with h | h
  · exact miss _ h e
  rw [Finset.mem_singleton.mp h] at e
  exact no ((G.mem_neighborFinset ..).mpr e)

lemma Base.exists_w (k : Base G s c S L y) : (G.neighborFinset y).Nonempty := by
  apply Finset.card_pos.mp
  have := k.reserve_size
  have := k.many
  omega

lemma FreeBase.neighbors (k : FreeBase G s c S L y)
    (hv : v ∈ missing G c S (G.neighborFinset y)) :
    G.neighborFinset v = G.neighborFinset y := by
  obtain ⟨w,hw⟩ := k.toBase.exists_w
  have := k.minimal.hadm.1 v w ((G.mem_neighborFinset ..).mp (k.sees hv hw))
  have := k.toBase.deg hw
  have := k.toBase.reserve_size
  have := accCount_add_inaccCount G c S
  exact tight (k.sees hv) (by omega)

lemma Base.self_missing (k : Base G s c S L y) :
    y ∈ missing G c S (G.neighborFinset y) :=
  Finset.mem_filter.mpr ⟨k.paired.2.1,S,mem_accClasses_self G c S,
    fun _ h e => (Finset.mem_sdiff.mp h).2 ((G.mem_neighborFinset ..).mpr e)⟩

lemma FreeBase.isolated (k : FreeBase G s c S L y)
    (hv : v ∈ missing G c S (G.neighborFinset y)) : Misses G (Bset G c S) v := by
  intro z hz e
  have h := (G.mem_neighborFinset ..).mpr e
  rw [k.neighbors hv] at h
  exact memB.mp hz (k.toBase.name h)

lemma FreeBase.upper (k : FreeBase G s c S L y) :
    (missing G c S (G.neighborFinset y)).card ≤ 2 * inaccCount G c S + 1 := by
  obtain ⟨w,hw⟩ := k.toBase.exists_w
  rw [← k.toBase.deg hw,← card_neighborFinset_eq_degree]
  exact Finset.card_le_card @fun _ h => (G.mem_neighborFinset ..).mpr
    ((G.mem_neighborFinset ..).mp (k.sees h hw)).symm

/-! ## The local problem with two empty places -/

def coreMarks (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) (S X : Fin r) (y : V) :=
  (core c (G.neighborFinset y) X).filter
    (fun x => ∃ i ∈ (accClasses G c S).erase X, Misses G (core c (G.neighborFinset y) i) x)

structure Chosen (G : SimpleGraph V) [DecidableRel G.Adj] (s b : ℕ)
    (c : V → Fin r) (S L X : Fin r) (y : V) : Prop where
  base : FreeBase G s c S L y
  count : inaccCount G c S = b
  best : Best G s b (accClasses G c S) X y c S L
  bound : ∀ v ∈ core c (G.neighborFinset y) X, degIn G (Bset G c S) v ≤ 2*b

lemma Chosen.minimal (k : Chosen G s b c S L X y) : IsMinCounterexample r s G := k.base.minimal

lemma Chosen.maximum (k : Chosen G s b c S L X y) : HasMaxAccess G r s c S L :=
  k.base.toBase.maximum

lemma Chosen.target (k : Chosen G s b c S L X y) : X ∈ accClasses G c S :=
  (Finset.mem_erase.mp k.best.mem.2.2).2

lemma Chosen.ne (k : Chosen G s b c S L X y) : X ≠ S :=
  (Finset.mem_erase.mp k.best.mem.2.2).1

lemma Chosen.two (k : Chosen G s b c S L X y) : 2 ≤ b := k.count ▸ k.base.toBase.two

lemma Chosen.br (k : Chosen G s b c S L X y) : b < r := by
  have := k.count
  have := accCount_add_inaccCount G c S
  have := k.base.toBase.many
  omega

lemma Chosen.pal (k : Chosen G s b c S L X y) : (palette G c S X).card = b+1 := by
  have ne : X ∉ inaccClasses G c S := fun h => (Finset.mem_sdiff.mp h).2 k.target
  rw [palette,Finset.card_insert_of_notMem ne]
  exact congrArg (fun n => n+1) k.count

def Chosen.names (k : Chosen G s b c S L X y) : Fin b ≃ inaccClasses G c S :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact k.count)).symm

lemma outside_palette (i : Fin r) :
    i ∉ palette G c S X ↔ i ∈ (accClasses G c S).erase X := by
  simp [palette,inaccClasses]

lemma Chosen.center (k : Chosen G s b c S L X y) (hx : x ∈ core c (G.neighborFinset y) X)
    (nm : x ∉ coreMarks G c S X y) : (degIn G (Bset G c S) x : ℤ) ≤ (b : ℤ) + 1 + epsInt G r x := by
  rw [← k.count]
  apply center_bound k.target (Finset.mem_sdiff.mp hx).1
  intro h
  obtain ⟨i,hi,miss⟩ := (mark_iff k.target (mem_core.mp hx).1).mp h
  exact nm (Finset.mem_filter.mpr ⟨hx,i,hi,fun _ hv => miss _ (Finset.mem_sdiff.mp hv).1⟩)

lemma Chosen.budget (k : Chosen G s b c S L X y) (hv : v ∈ Bset G c S)
    (nv : v ∉ missing G c S (G.neighborFinset y)) :
    degIn G (Bset G c S) v + degIn G (core c (G.neighborFinset y) X) v +
      degIn G (G.neighborFinset y) v + accCount G c S ≤ G.degree v + 1 := by
  let W := G.neighborFinset y
  let A := core c W X
  let B := Bset G c S
  let Z := B ∪ A ∪ W
  let O := (accClasses G c S).erase X
  have sub : O ⊆ ((G.neighborFinset v \ N_in G Z v).image c) := by
    intro i hi
    obtain ⟨ne,ha⟩ := Finset.mem_erase.mp hi
    have hm : Meets G (core c W i) v := by
      by_contra hn
      exact nv (Finset.mem_filter.mpr ⟨hv,i,ha,(not_meets_iff_misses ..).mp hn⟩)
    obtain ⟨z,hz,e⟩ := hm
    obtain ⟨cz,nw⟩ := mem_core.mp hz
    refine Finset.mem_image.mpr ⟨z,Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr e,?_⟩,cz⟩
    intro h
    rcases Finset.mem_union.mp ((Finset.mem_union.mp (mem_N_in.mp h).2).resolve_right nw) with a | a
    · exact memB.mp a (cz.symm ▸ ha)
    exact ne (cz.symm.trans (mem_core.mp a).1)
  have h1 := (Finset.card_le_card sub).trans Finset.card_image_le
  have h2 : (G.neighborFinset v \ N_in G Z v).card + degIn G Z v = G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have d1 : Disjoint B A := Disjoint.mono (Finset.Subset.refl _) Finset.sdiff_subset
    (CleanState.disj_X0_B0 k.target).symm
  have d2 : Disjoint (B ∪ A) W := by
    rw [Finset.disjoint_left]
    intro z hz hw
    rcases Finset.mem_union.mp hz with h | h
    · exact memB.mp h (k.base.toBase.name hw)
    exact (mem_core.mp h).2 hw
  have h3 : degIn G Z v = degIn G B v + degIn G A v + degIn G W v := by
    rw [degIn_union_disjoint G d2,degIn_union_disjoint G d1]
  have h4 : O.card + 1 = accCount G c S := Finset.card_erase_add_one k.target
  change degIn G B v + degIn G A v + degIn G W v + accCount G c S ≤ _
  omega

/-- Both inequalities of (17), with a separate sign condition for bars. -/
structure BarBound (G : SimpleGraph V) [DecidableRel G.Adj] (r b a : ℕ)
    (v : V) (d : ℕ) (bars : Finset V) : Prop where
  total : (d : ℤ) + bars.card ≤ (b : ℤ) + 1 + epsInt G r v
  small : 0 < bars.card → d + bars.card ≤ a
  sign : ∀ w ∈ bars, epsInt G r v + epsInt G r w ≤ 0

lemma Chosen.initial_bars (k : Chosen G s b c S L X y) (hv : v ∈ Bset G c S)
    (nv : v ∉ missing G c S (G.neighborFinset y)) :
    BarBound G r b (accCount G c S) v
      (degIn G (Bset G c S) v + degIn G (core c (G.neighborFinset y) X) v)
      (N_in G (G.neighborFinset y) v) := by
  have h := k.budget hv nv
  have := k.count
  have := accCount_add_inaccCount G c S
  refine ⟨?_,?_,fun _ hw => epsInt_add_le_zero k.minimal.hadm.1 (mem_N_in.mp hw).1⟩
  · unfold epsInt
    unfold degIn at h ⊢
    omega
  intro hp
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hp
  have := k.minimal.hadm.1 _ _ (mem_N_in.mp hw).1
  have := k.base.toBase.deg (mem_N_in.mp hw).2
  unfold degIn at h ⊢
  omega

section Restoration

variable {H J : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel J.Adj]
  {B B' : V → Finset V} {M C₀ D₀ : Finset V} {o : Option (PortShortening V)}

/-- A bar is oriented from its payer to a reserve vertex. Reserve vertices
always carry their actual global colors, including those outside the palette. -/
def Respects (B : V → Finset V) (D : Finset V) (f : V → Fin r) :=
  ∀ v ∈ D, ∀ w ∈ B v, f v ≠ f w

def Ports (H : SimpleGraph V) (D T : Finset V) (B : V → Finset V) (t p : V) :=
  Boundary H (D \ T) t p ∨ (t ∈ T ∧ p ∈ B t)

def initialBars (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) :=
  N_in G W v

def Replay (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph V)
    (C₀ D₀ C D M R W : Finset V) (B : V → Finset V) (s q b : ℕ)
    (F : Finset (Fin r)) : Prop :=
  ∀ E ⊆ M, ∀ f g : V → Fin r, ProperOn H (zone C D E) f → ProperOn H (zone C D E) g →
    Respects B D f → Respects B D g →
    (f = g ∨ (3 ≤ b ∧ ∃ w ∈ D \ R, ∀ p, p ≠ w → f p = g p)) →
    ∃ a h : V → Fin r, ProperOn G (zone C₀ D₀ E) a ∧ ProperOn G (zone C₀ D₀ E) h ∧
      Respects (initialBars G W) D₀ a ∧ Respects (initialBars G W) D₀ h ∧
      (∀ p ∈ W, a p = f p ∧ h p = g p) ∧
      (∀ p ∈ zone C D E, a p = f p ∧ h p = g p) ∧
      (∀ p ∈ zone C₀ D₀ E, p ∉ zone C D E → a p ∈ F ∧ a p = h p) ∧
      (∀ i ∈ F, tally (zone C₀ D₀ E) a i + q = tally (zone C D E) f i + s)

/-- The underlying payer step is the ordinary one. Its missing-port case
can now shorten a path to the reserve instead. -/
structure BarStep (G : SimpleGraph V) [DecidableRel G.Adj] (r b : ℕ) (M C D : Finset V)
    (H : SimpleGraph V) [DecidableRel H.Adj] (J : SimpleGraph V) [DecidableRel J.Adj]
    (x : V) (T : Finset V) (o : Option (PortShortening V)) (B B' : V → Finset V) : Prop where
  step : LocalCount.Step G r b M C D H J x T o
  keep : ∀ i ∈ D \ T, B i ⊆ B' i
  away : ∀ i ∈ D, ∀ w ∈ B i, w ∉ D
  one : OnePort (Ports H D T B) (insert x T)
  different : ∀ (f : V → Fin r) (F : Finset (Fin r)), ProperOn J (D \ T) f →
    Respects B' (D \ T) f → NoCommon (Ports H D T B) (insert x T) F f

lemma BarStep.assign (d : BarStep G r b M C D H J x T o B B') (hb : 2 ≤ b) (hd : Disjoint C D)
    (hl : F.card = b + 1) {a g : V → Fin r}
    (ha : ProperOn J (D \ T) a) (hg : ProperOn J (D \ T) g)
    (ba : Respects B' (D \ T) a) (bg : Respects B' (D \ T) g)
    (diff : a = g ∨ (3 ≤ b ∧ ∃ w ∈ (D \ T) \ record H D T R x b, ∀ p, p ≠ w → a p = g p)) :
    ∃ h : V → Fin r, Rainbow (insert x T) F h ∧ Fits (Ports H D T B) (insert x T) a h ∧
      Fits (Ports H D T B) (insert x T) g h := by
  have ck : (insert x T).card = b+1 := by
    rw [Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hd d.step.cut.center
      (d.step.cut.sub h)), d.step.cut.size]
  rcases diff with rfl | ⟨hb3,w,hw,he⟩
  · obtain ⟨h,hh,ok⟩ := lift_clique_step (by omega) ck hl d.one (d.different _ _ ha ba)
    exact ⟨h,hh,ok,ok⟩
  obtain ⟨hw',hn⟩ := Finset.mem_sdiff.mp hw
  have lt : ¬ b ≤ degIn H (insert x T) w := fun h =>
    hn (Finset.mem_filter.mpr ⟨hw',Or.inr ⟨hb3,h⟩⟩)
  refine lift_clique_common_step hb3 ck hl d.one (d.different _ _ ha ba)
    (d.different _ _ hg bg) he ?_
  refine le_trans (b := degIn H (insert x T) w) ?_ (by omega)
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
  rcases hp with hp | ⟨it,wb⟩
  · exact mem_N_in.mpr ⟨hp.1.symm,hi⟩
  exact (d.away _ (d.step.cut.sub it) _ wb (Finset.mem_sdiff.mp hw').1).elim

lemma BarStep.restore (d : BarStep G r b M C D H J x T o B B') (hd : Disjoint C D) (he : E ⊆ M)
    (sub : ∀ i ∈ D, B i ⊆ W) (dw : Disjoint (insert x T) W)
    {a g : V → Fin r} (ha : Rainbow (insert x T) F a)
    (hg : ProperOn J (zone (C.erase x) (D \ T) E) g) (bg : Respects B' (D \ T) g)
    (fit : Fits (Ports H D T B) (insert x T) g a) :
    ProperOn H (zone C D E) (patch (insert x T) a g) ∧
      Respects B D (patch (insert x T) a g) := by
  refine ⟨d.step.restore hd he ha hg (fun i hi p h => fit i hi p (Or.inl h)),?_⟩
  intro i hi w hw
  rw [patch_out (fun h => Finset.disjoint_left.mp dw h (sub i hi hw))]
  by_cases it : i ∈ T
  · have ik : i ∈ insert x T := Finset.mem_insert.mpr (Or.inr it)
    rw [patch_in ik]
    exact fit i ik w (Or.inr ⟨it,hw⟩)
  have h' := Finset.mem_sdiff.mpr ⟨hi,it⟩
  have ix : i ≠ x := fun e => Finset.disjoint_left.mp hd d.step.cut.center (e ▸ hi)
  rw [patch_out (show i ∉ insert x T by simp [ix,it])]
  exact bg i h' w (d.keep i h' hw)

lemma BarStep.replay (d : BarStep G r b M C D H J x T o B B') (hd : Disjoint C D)
    (hb : 2 ≤ b) (hl : F.card = b + 1)
    (subB : ∀ i ∈ D, B i ⊆ W) (dw : Disjoint (insert x T) W)
    (prev : Replay G H C₀ D₀ C D M R W B s (q+1) b F) :
    Replay G J C₀ D₀ (C.erase x) (D \ T) M (record H D T R x b) W B' s q b F := by
  intro E he a g ha hg ba bg diff
  have sub : D \ T ⊆ zone (C.erase x) (D \ T) E := @fun _ hz => Finset.mem_union_right _ hz
  obtain ⟨h,hh,fa,fg⟩ := d.assign hb hd hl (ha.mono sub) (hg.mono sub) ba bg diff
  let K := insert x T
  have eq : patch K h a = patch K h g ∨
      (3 ≤ b ∧ ∃ w ∈ D \ R, ∀ p, p ≠ w → patch K h a p = patch K h g p) := by
    rcases diff with rfl | ⟨hb3,w,hw,hw'⟩
    · exact Or.inl rfl
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hw
    refine Or.inr ⟨hb3,w,Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,
      fun hz => hn (Finset.mem_filter.mpr ⟨hw,Or.inl hz⟩)⟩,fun p hp => ?_⟩
    simp [patch,hw' p hp]
  obtain ⟨p1,b1⟩ := d.restore hd he subB dw hh ha ba fa
  obtain ⟨p2,b2⟩ := d.restore hd he subB dw hh hg bg fg
  obtain ⟨a',g',pa,pg,ra,rg,res,agree,new,sz⟩ := prev E he _ _ p1 p2 b1 b2 eq
  obtain ⟨part,dis⟩ := d.step.partition hd he
  refine ⟨a',g',pa,pg,ra,rg,?_,?_,?_,?_⟩
  · intro i hi
    have ni : i ∉ K := fun h' => Finset.disjoint_left.mp dw h' hi
    exact ⟨(res _ hi).1.trans (patch_out ni),(res _ hi).2.trans (patch_out ni)⟩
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

end Restoration

variable {H J : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel J.Adj]
  {B : V → Finset V} {o : Option (PortShortening V)} {Z : Finset V}

structure Stage (G : SimpleGraph V) [DecidableRel G.Adj] (s b : ℕ) (c : V → Fin r)
    (S X : Fin r) (y : V) (q : ℕ) (C D : Finset V)
    (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V) (B : V → Finset V) : Prop where
  lift : Replay G H (core c (G.neighborFinset y) X) (Bset G c S) C D
    (coreMarks G c S X y) R (G.neighborFinset y) B s q b (palette G c S X)
  centers : C ⊆ core c (G.neighborFinset y) X
  payers : D ⊆ Bset G c S
  kept : coreMarks G c S X y ⊆ C
  untouched : missing G c S (G.neighborFinset y) ⊆ D
  isolated : ∀ v ∈ missing G c S (G.neighborFinset y), degIn H D v = 0
  removed : ∀ p ∈ Bset G c S, p ∉ D → ¬ IsLarge G r p
  cardD : D.card = b*q+1
  cardC : C.card + 2 = q
  old : G ≤ H
  same : ∀ z ∈ C, ∀ p, H.Adj z p ↔ G.Adj z p
  sign : ∀ p ∈ D, ∀ z ∈ D, H.Adj p z → epsInt G r p + epsInt G r z ≤ 0
  localBound : ∀ p ∈ D, (degIn H D p : ℤ) + degIn G C p ≤ (b : ℤ) + 1 + epsInt G r p
  internal : ∀ p ∈ D, (degIn H D p : ℤ) ≤ (b : ℤ) + epsInt G r p
  proper : ∃ f : V → Fin b, ProperOn H D f
  clean : CleanOn H D b
  sparse : ∀ p ∈ R, degIn H D p ≤ 1 ∧ (0 < degIn G C p → 0 ≤ epsInt G r p)
  bars : ∀ i ∈ D, B i ⊆ G.neighborFinset y
  bound : ∀ i ∈ D, i ∉ missing G c S (G.neighborFinset y) →
    BarBound G r b (accCount G c S) i (degIn H D i + degIn G C i) (B i)

lemma Chosen.initial (k : Chosen G s b c S L X y) :
    Stage G s b c S X y s (core c (G.neighborFinset y) X) (Bset G c S) G ∅
      (initialBars G (G.neighborFinset y)) := by
  have bd := fun p (hp : p ∈ Bset G c S) => payer_bound k.target hp
  rw [k.count] at bd
  refine ⟨?_,Finset.Subset.refl _,Finset.Subset.refl _,Finset.filter_subset _ _,
    Finset.filter_subset _ _,fun _ h => (misses_iff_degIn_zero ..).mp (k.base.isolated h),
    fun _ h hn => (hn h).elim,?_,k.base.toBase.core_size k.target,le_rfl,
    fun _ _ _ => Iff.rfl,fun _ _ _ _ e => epsInt_add_le_zero k.minimal.hadm.1 e,
    ?_,?_,?_,?_,fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ _ => @fun _ h => (mem_N_in.mp h).2,fun _ hp => k.initial_bars hp⟩
  · intro E _ a g ha hg ba bg _
    exact ⟨a,g,ha,hg,ba,bg,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩,
      fun _ h hn => (hn h).elim,fun _ _ => rfl⟩
  · rw [← k.count]; exact (card_Aset_and_Bset k.maximum.1 k.minimal.hfail).2
  · intro i hi
    have le : degIn G (core c (G.neighborFinset y) X) i ≤ degIn G (colorClass c X) i :=
      subdeg Finset.sdiff_subset
    have := bd _ hi
    omega
  · intro p hp
    have := bd p hp
    have := (meets_iff_degIn_pos ..).mp (Bset_meets_acc hp k.target)
    omega
  · let f : V → Fin b := fun p => if h : c p ∈ inaccClasses G c S then k.names.symm ⟨c p,h⟩
        else ⟨0,by have := k.two; omega⟩
    refine ⟨f,fun p hp z hz e eq => ?_⟩
    have h1 : c p ∈ inaccClasses G c S := (Finset.mem_filter.mp hp).2
    have h2 : c z ∈ inaccClasses G c S := (Finset.mem_filter.mp hz).2
    simp only [f,h1,h2,↓reduceDIte] at eq
    exact k.maximum.1.2.1 _ _ e (congrArg Subtype.val (k.names.symm.injective eq))
  · rw [← k.count]; exact k.base.clean

lemma Stage.disj (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y) :
    Disjoint C D := Disjoint.mono (p.centers.trans Finset.sdiff_subset) p.payers
      (CleanState.disj_X0_B0 k.target)

lemma Stage.indep (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hu : u ∈ C) (hv : v ∈ C) : ¬ H.Adj u v := fun e =>
  k.maximum.1.2.1 _ _ ((p.same _ hu _).mp e)
    ((mem_core.mp (p.centers hu)).1.trans (mem_core.mp (p.centers hv)).1.symm)

lemma Stage.ore (p : Stage G s b c S X y q C D H R B) : OreOn H D b :=
  ore_of_bound p.internal p.sign

lemma Stage.delete (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hv : v ∈ D) : ∃ f : V → Fin b, ExactOn H (D.erase v) q f := by
  obtain ⟨f,hf⟩ := p.proper
  exact exact_of_balance (by have := k.two; omega)
    (by have := p.cardD; have := Finset.card_erase_add_one hv; omega)
    (delete_balance k.minimal k.two k.br p.cardD p.ore.induced hf.colorable p.clean hv)

lemma Stage.away (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hv : v ∈ D) : v ∉ G.neighborFinset y := fun hw => memB.mp (p.payers hv) (k.base.toBase.name hw)

lemma Stage.active (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hx : x ∈ C) (e : G.Adj v x) : v ∉ missing G c S (G.neighborFinset y) := by
  intro h
  have z := (G.mem_neighborFinset ..).mpr e
  rw [k.base.neighbors h] at z
  exact (mem_core.mp (p.centers hx)).2 z

lemma Stage.not_bad (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (sv : N_in G C v = {x}) : v ∉ missing G c S (G.neighborFinset y) :=
  p.active k (mem_N_in.mp (by rw [sv]; exact Finset.mem_singleton_self _ :
    x ∈ N_in G C v)).2 (solo_edge sv)

/-- Members of the missing-core shore survive a cut and cannot serve
as any of its ports, even after earlier edge additions. -/
lemma Stage.outside_cut (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (d : Cut G H C D (coreMarks G c S X y) r b x T)
    (hv : v ∈ missing G c S (G.neighborFinset y)) :
    v ∈ D \ T ∧ Misses H C v ∧ Misses H D v ∧ ∀ i ∈ insert x T, ¬ Ports H D T B i v := by
  have mc : Misses H C v := fun _ hi e => p.active k hi ((p.same _ hi _).mp e.symm).symm hv
  have md : Misses H D v := (misses_iff_degIn_zero ..).mpr (p.isolated _ hv)
  refine ⟨Finset.mem_sdiff.mpr ⟨p.untouched hv,fun ht => p.not_bad k (d.solo _ ht) hv⟩,mc,md,?_⟩
  intro i hi port
  rcases port with ⟨e,_⟩ | ⟨it,bar⟩
  · rcases Finset.mem_insert.mp hi with rfl | it
    · exact mc _ d.center e.symm
    exact md _ (d.sub it) e.symm
  exact p.away k (p.untouched hv) (p.bars _ (d.sub it) bar)

lemma Stage.solo_bar (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hv : v ∈ D) (sv : N_in G C v = {x}) : (B v).card + 1 ≤ accCount G c S := by
  by_cases pos : 0 < (B v).card
  · have := (p.bound v hv (p.not_bad k sv)).small pos
    rw [show degIn G C v = 1 by rw [degIn,sv,Finset.card_singleton]] at this
    omega
  have := k.base.toBase.many
  omega

lemma Chosen.stock (k : Chosen G s b c S L X y) {n : ℕ}
    (le : T.card + n ≤ 2 * accCount G c S - 1) :
    ∃ A ⊆ G.neighborFinset y, A.card = n ∧ Disjoint A T := by
  let W := G.neighborFinset y
  have sub : W ⊆ (W \ T) ∪ T := by
    intro i hi
    by_cases h : i ∈ T
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h' : W.card + 1 = 2 * accCount G c S := k.base.toBase.reserve_size
  obtain ⟨A,ha,sz⟩ := take_card (T := W \ T) (b := n) (by omega)
  exact ⟨A,ha.trans Finset.sdiff_subset,sz,Finset.disjoint_left.mpr
    @fun _ hi => (Finset.mem_sdiff.mp (ha hi)).2⟩

lemma Stage.solo_misses (p : Stage G s b c S X y q C D H R B)
    (hs : N_in G C v = {x}) : Misses H (C.erase x) v := by
  intro i hi e
  obtain ⟨ne,hc⟩ := Finset.mem_erase.mp hi
  exact ne (solo_only hs hc ((p.same _ hc _).mp e.symm).symm)

/-- The accessible part of the local palette after reallocating the reserve
and possibly exporting one mark. -/
structure Layout (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (S X : Fin r) (y : V) (T E : Finset V) (a : V → Fin r) : Prop where
  proper : IsProper G a
  sub : T ⊆ G.neighborFinset y
  target : colorClass a X = (core c (G.neighborFinset y) X \ E) ∪ T
  side : ∀ z, a z ∈ accClasses G c S ↔ c z ∈ accClasses G c S

lemma Layout.dom (h : Layout G c S X y T E g) (z : V) :
    z ∈ zone (core c (G.neighborFinset y) X) (Bset G c S) E ∪ T ↔
      g z ∈ palette G c S X := by
  have side : g z ∈ inaccClasses G c S ↔ z ∈ Bset G c S := by
    simp only [inaccClasses, Finset.mem_sdiff, Finset.mem_univ, true_and, h.side, memB]
  rw [zone,Finset.mem_union,Finset.mem_union,palette,Finset.mem_insert,side,
    ← memC (c := g) (X := X) (v := z),h.target,Finset.mem_union]
  tauto

lemma Layout.onW (h : Layout G c S X y T E g) (hw : w ∈ G.neighborFinset y) :
    g w = X ↔ w ∈ T := by
  rw [← memC (c := g) (X := X) (v := w),h.target,Finset.mem_union]
  exact or_iff_right (fun he => (mem_core.mp (Finset.mem_sdiff.mp he).1).2 hw)

lemma Chosen.sep (k : Chosen G s b c S L X y) :
    Disjoint (zone (core c (G.neighborFinset y) X) (Bset G c S) E) (G.neighborFinset y) := by
  rw [Finset.disjoint_left]
  intro z hz hw
  rcases Finset.mem_union.mp hz with h | h
  · exact (mem_core.mp (Finset.mem_sdiff.mp h).1).2 hw
  exact memB.mp h (k.base.toBase.name hw)

lemma Chosen.extend_prop (k : Chosen G s b c S L X y)
    (ht : T ⊆ G.neighborFinset y)
    (hp : ProperOn G (zone (core c (G.neighborFinset y) X) (Bset G c S) E) g)
    (hb : Respects (initialBars G (G.neighborFinset y)) (Bset G c S) g) :
    ProperOn G (zone (core c (G.neighborFinset y) X) (Bset G c S) E ∪ T) g := by
  have cross : ∀ w ∈ T, ∀ z, G.Adj w z → g z ≠ g w := by
    intro w hw z e
    exact hb z (k.base.free w (ht hw) ((G.mem_neighborFinset ..).mpr e)) w
      (mem_N_in.mpr ⟨e.symm,ht hw⟩)
  intro i hi j hj e
  rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
  · exact hp i hi j hj e
  · exact cross j hj i e.symm
  · exact Ne.symm (cross i hi j e)
  exact (k.base.avoid (ht hi) (k.base.toBase.name (ht hj)) e).elim

lemma Stage.zone_sub (p : Stage G s b c S X y q C D H R B) :
    zone C D E ⊆ zone (core c (G.neighborFinset y) X) (Bset G c S) E := by
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨p.centers (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩)
  exact Finset.mem_union_right _ (p.payers h)

lemma Stage.second (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (keep : Preserve H D R Z A b W) (hp : ProperOn H Z g)
    (eq : ∀ z ∈ Z, g z = X ↔ z ∈ A) (bg : Respects B D g)
    (clear : ∀ w ∈ W, B w = ∅) :
    ∃ a : V → Fin r, ProperOn H Z a ∧ Respects B D a ∧
      (g = a ∨ (3 ≤ b ∧ ∃ w ∈ D \ R, ∀ i, i ≠ w → g i = a i)) ∧
      (∀ w ∈ G.neighborFinset y, a w = g w) ∧
      ∀ w ∈ W, w ∈ Z ∧ a w = X ∧ ∀ i, i ≠ w → g i = a i := by
  by_cases h : W = ∅
  · subst W
    exact ⟨g,hp,bg,Or.inl rfl,fun _ _ => rfl,fun _ he => (Finset.notMem_empty _ he).elim⟩
  obtain ⟨a,ha,diff,move⟩ := LocalCount.second keep hp eq
  obtain ⟨_,w,hw,ew,_⟩ := Or.resolve_left keep h
  have ww : w ∈ W := by rw [ew]; exact Finset.mem_singleton_self _
  have same := (move w ww).2.2
  have fix : ∀ z ∈ G.neighborFinset y, a z = g z :=
    fun _ hz => (same _ (fun e => p.away k (Finset.mem_sdiff.mp hw).1 (e ▸ hz))).symm
  refine ⟨a,ha,?_,diff,fix,move⟩
  intro i hi z hz
  have ne : i ≠ w := by
    intro e; subst i; rw [clear w ww] at hz; exact Finset.notMem_empty _ hz
  rw [← same i ne,fix _ (p.bars _ hi hz)]
  exact bg _ hi _ hz

lemma Stage.prepare (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    {base : V → Fin r} (lay : Layout G c S X y T E base)
    (part : Division H (zone C D E) A Z) {f : V → Fin b} (hf : ProperOn H Z f)
    (avoid : ∀ v ∈ D, v ∈ A → Disjoint T (B v)) :
    ∃ g : V → Fin r, ProperOn H (zone C D E) g ∧ Respects B D g ∧
      (∀ z ∈ zone C D E, g z = X ↔ z ∈ A) ∧
      (∀ z ∈ Z, g z = (k.names (f z)).1) ∧
      (∀ w ∈ G.neighborFinset y, g w = base w) := by
  let U := zone C D E
  let U₀ := zone (core c (G.neighborFinset y) X) (Bset G c S) E
  let N := G.neighborFinset y
  have partition : U = A ∪ Z := part.split
  let g : V → Fin r := patch N base (fun z => if z ∈ A then X else (k.names (f z)).1)
  have ne : ∀ i, (k.names i).1 ≠ X := fun i h =>
    (Finset.mem_sdiff.mp (k.names i).2).2 (h.symm ▸ k.target)
  have sub : U ⊆ U₀ := p.zone_sub
  have sep : Disjoint U₀ N := k.sep
  have outsideW : ∀ z ∈ U, z ∉ N := fun _ h => Finset.disjoint_left.mp sep (sub h)
  have ga : ∀ z ∈ U, g z = X ↔ z ∈ A := by
    intro z hz
    unfold g; rw [patch_out (outsideW _ hz)]
    by_cases h : z ∈ A
    · simp [h]
    simp [h,ne]
  have gu : ∀ z ∈ Z, g z = (k.names (f z)).1 := by
    intro z hz
    have h : z ∉ A := fun ha => Finset.disjoint_left.mp part.disj ha hz
    have zu : z ∈ U := by rw [partition]; exact Finset.mem_union_right _ hz
    simp [g,patch,outsideW _ zu,h]
  have pg : ProperOn H U g := by
    intro i hi j hj e eq
    by_cases h : i ∈ A
    · exact part.indep _ h _ ((ga _ hj).mp (eq.symm.trans ((ga _ hi).mpr h))) e
    have hj' : j ∉ A := fun h' => h ((ga _ hi).mp (eq.trans ((ga _ hj).mpr h')))
    have ui := (Finset.mem_union.mp (partition ▸ hi)).resolve_left h
    have uj := (Finset.mem_union.mp (partition ▸ hj)).resolve_left hj'
    rw [gu _ ui,gu _ uj] at eq
    exact hf _ ui _ uj e (k.names.injective (Subtype.ext eq))
  have gw : ∀ w ∈ N, g w = base w := fun _ hw => patch_in hw
  have bg : Respects B D g := by
    intro i hi w hw eq
    have wn := p.bars _ hi hw
    have iu : i ∈ U := Finset.mem_union_right _ hi
    rw [gw _ wn] at eq
    by_cases h : i ∈ A
    · exact Finset.disjoint_left.mp (avoid i hi h)
        ((lay.onW wn).mp (eq.symm.trans ((ga _ iu).mpr h))) hw
    have iz := (Finset.mem_union.mp (partition ▸ iu)).resolve_left h
    rw [gu _ iz] at eq
    exact (Finset.mem_sdiff.mp (k.names (f i)).2).2 (by
      rw [eq,lay.side]; exact k.base.toBase.name wn)
  exact ⟨g,pg,bg,ga,gu,gw⟩

/-- Restoration adds s - q members per local color. Only X receives
the additional group T from the reserve. -/
lemma Chosen.lifted_sizes (k : Chosen G s b c S L X y) {U U₀ : Finset V}
    {f : V → Fin b} {a : V → Fin r} (partition : U = A ∪ Z)
    (ga : ∀ z ∈ U, g z = X ↔ z ∈ A) (gu : ∀ z ∈ Z, g z = (k.names (f z)).1)
    (ax : ∀ w ∈ T, a w = X) (dis : Disjoint U₀ T)
    (sz : ∀ i ∈ palette G c S X, tally U₀ a i + q = tally U g i + s) :
    tally (U₀ ∪ T) a X + q = A.card + T.card + s ∧
      ∀ i, tally (U₀ ∪ T) a (k.names i).1 + q = tally Z f i + s := by
  have xl : X ∈ palette G c S X := Finset.mem_insert.mpr (Or.inl rfl)
  have ne : ∀ i, (k.names i).1 ≠ X := fun i h =>
    (Finset.mem_sdiff.mp (k.names i).2).2 (h.symm ▸ k.target)
  constructor
  · have eq : U.filter (fun z => g z = X) = A := by
      ext z
      rw [Finset.mem_filter]
      exact ⟨fun h => (ga z h.1).mp h.2,fun ha => by
        have hu : z ∈ U := by rw [partition]; exact Finset.mem_union_left _ ha
        exact ⟨hu,(ga _ hu).mpr ha⟩⟩
    have hsz := sz _ xl
    rw [show tally U g X = A.card by unfold tally; rw [eq]] at hsz
    have tc : tally T a X = T.card := by
      unfold tally
      congr 1
      ext z
      rw [Finset.mem_filter]
      exact ⟨And.left,fun ht => ⟨ht,ax _ ht⟩⟩
    rw [tally_union dis,tc]
    omega
  · intro i
    have il : (k.names i).1 ∈ palette G c S X := Finset.mem_insert.mpr (Or.inr (k.names i).2)
    have eq : U.filter (fun z => g z = (k.names i).1) = Z.filter (fun z => f z = i) := by
      ext z
      rw [Finset.mem_filter,Finset.mem_filter]
      constructor
      · rintro ⟨hz,ez⟩
        have na : z ∉ A := fun h' => ne i (ez.symm.trans ((ga _ hz).mpr h'))
        have zu := (Finset.mem_union.mp (partition ▸ hz)).resolve_left na
        exact ⟨zu,k.names.injective (Subtype.ext ((gu _ zu).symm.trans ez))⟩
      rintro ⟨zu,ez⟩
      exact ⟨by rw [partition]; exact Finset.mem_union_right _ zu,by rw [gu _ zu,ez]⟩
    have hsz := sz _ il
    rw [show tally U g (k.names i).1 = tally Z f i by unfold tally; rw [eq]] at hsz
    have tc : tally T a (k.names i).1 = 0 := by
      rw [tally,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hw,ew⟩ := Finset.mem_filter.mp hw
      exact ne i (ew.symm.trans (ax _ hw))
    rw [tally_union dis,tc,add_zero]
    exact hsz

/-- First assign the b payer colors and X, then restore in reverse order.
The two lifted colorings coincide away from the optional retained move. -/
lemma Stage.paint (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    {base : V → Fin r} (lay : Layout G c S X y T E base) (he : E ⊆ coreMarks G c S X y)
    (part : Division H (zone C D E) A Z) {f : V → Fin b} (hf : ProperOn H Z f)
    (avoid : ∀ v ∈ D, v ∈ A → Disjoint T (B v))
    (keep : Preserve H D R (zone C D E) A b W) (clear : ∀ w ∈ W, B w = ∅) :
    ∃ a : V → Fin r, IsProper G a ∧
      (∀ i, i ∉ palette G c S X → colorClass a i = colorClass base i) ∧
      (∀ w ∈ G.neighborFinset y, a w = base w) ∧
      (∀ i ∈ zone C D E, a i = X ↔ i ∈ A) ∧
      (colorClass a X).card + q = A.card + T.card + s ∧
      (∀ w ∈ W, Misses G (colorClass a X) w) ∧
      ∀ i, (colorClass a (k.names i).1).card + q = tally Z f i + s := by
  let U := zone C D E
  let U₀ := zone (core c (G.neighborFinset y) X) (Bset G c S) E
  let N := G.neighborFinset y
  have partition : U = A ∪ Z := part.split
  have sub : U ⊆ U₀ := p.zone_sub
  have sep : Disjoint U₀ N := k.sep
  obtain ⟨g,pg,bg,ga,gu,gw⟩ := p.prepare k lay part hf avoid
  obtain ⟨g',pg',bg',diff,gw',move⟩ := p.second k keep pg ga bg clear
  obtain ⟨a,h,pa,ph,ra,rh,res,ag,new,sz⟩ := p.lift E he g g' pg pg' bg bg' diff
  have atW : ∀ w ∈ N, a w = base w := fun w hw => (res w hw).1.trans (gw _ hw)
  have sameW : ∀ w ∈ N, a w = h w :=
    fun w hw => (res w hw).1.trans ((gw' w hw).symm.trans (res w hw).2.symm)
  have ax : ∀ w ∈ T, a w = X := fun w hw =>
    (atW w (lay.sub hw)).trans ((lay.onW (lay.sub hw)).mpr hw)
  have xl : X ∈ palette G c S X := Finset.mem_insert.mpr (Or.inl rfl)
  have mem : ∀ z ∈ U₀ ∪ T, a z ∈ palette G c S X := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | ht
    · by_cases hh : z ∈ U
      · rw [(ag _ hh).1]
        by_cases ha : z ∈ A
        · rw [(ga _ hh).mpr ha]; exact xl
        rw [gu _ ((Finset.mem_union.mp (partition ▸ hh)).resolve_left ha)]
        exact Finset.mem_insert.mpr (Or.inr (k.names _).2)
      exact (new _ hz hh).1
    rw [ax _ ht]; exact xl
  obtain ⟨prop,fix,cl⟩ := splice lay.proper lay.dom (k.extend_prop lay.sub pa ra) mem
  have dis : Disjoint U₀ T := Disjoint.mono (Finset.Subset.refl _) lay.sub sep
  have incl : U ⊆ U₀ ∪ T := @fun _ hi => Finset.mem_union_left _ (sub hi)
  have sizes := k.lifted_sizes partition ga gu ax dis sz
  refine ⟨patch (U₀ ∪ T) a base,prop,fix,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases h : i ∈ U₀ ∪ T
    · rw [patch_in h,atW _ hi]
    exact patch_out h
  · intro i hi
    rw [patch_in (incl hi),(ag _ hi).1]; exact ga i hi
  · rw [cl _ xl]
    exact sizes.1
  · intro w hw z hz e
    rw [cl _ xl] at hz
    obtain ⟨hz,az⟩ := Finset.mem_filter.mp hz
    obtain ⟨wz,moveX,oth⟩ := move _ hw
    apply k.extend_prop lay.sub ph rh _ (incl wz) _ hz e
    rw [(ag _ wz).2,moveX,← az]
    rcases Finset.mem_union.mp hz with hz | ht
    · by_cases zh : z ∈ U
      · rw [(ag _ zh).1,(ag _ zh).2,oth _ e.symm.ne]
      exact (new _ hz zh).2
    exact sameW _ (lay.sub ht)
  · intro i
    have il : (k.names i).1 ∈ palette G c S X := Finset.mem_insert.mpr (Or.inr (k.names i).2)
    rw [cl _ il]
    exact sizes.2 i

def Vacancy (M E : Finset V) := E = ∅ ∨ ∃ x ∈ M, E = {x}

omit [Fintype V] in
lemma Vacancy.sub (h : Vacancy A E) : E ⊆ A := by
  rcases h with rfl | ⟨x,hx,rfl⟩
  · exact Finset.empty_subset _
  exact Finset.singleton_subset_iff.mpr hx

lemma Chosen.vacancy (k : Chosen G s b c S L X y)
    (e : Vacancy (coreMarks G c S X y) E) (sub : T ⊆ G.neighborFinset y)
    (ct : T.card = E.card + 1) :
    ∃ a, Layout G c S X y T E a ∧ IsNearColoring G r s a X L := by
  rcases e with rfl | ⟨m,hm,rfl⟩
  · obtain ⟨a,ha,ax⟩ := k.base.arrange k.target k.target sub (by simpa [slots] using ct)
    exact ⟨a,⟨ha.near.2.1,sub,by simpa using ax,ha.same⟩,ha.near⟩
  obtain ⟨mc,i,hi,miss⟩ := Finset.mem_filter.mp hm
  obtain ⟨ix,ia⟩ := Finset.mem_erase.mp hi
  obtain ⟨a,ha,ax⟩ := k.base.arrange ia k.target sub (by simpa [slots,Ne.symm ix] using ct)
  have am : a m = X := memC.mp (by rw [ax]; exact Finset.mem_union_left _ mc)
  have hx : c m ∈ accClasses G c S := by rw [(mem_core.mp mc).1]; exact k.target
  have ma : Misses G (colorClass a i) m := by
    rw [ha.classes]
    intro z hz ed
    rcases Finset.mem_union.mp hz with hz | hz
    · exact miss _ hz ed
    exact k.base.avoid (Finset.mem_filter.mp hz).1 hx ed.symm
  have tr := ha.toTrial.send k.base.toBase k.target am ma
  refine ⟨_,⟨tr.near.2.1,sub,?_,tr.same⟩,tr.near⟩
  rw [shiftOne_colorClass_source a (Ne.symm ix),ax]
  ext z
  by_cases zm : z = m
  · subst z
    have h : m ∉ T := fun h => (mem_core.mp mc).2 (sub h)
    simp [h]
  simp [zm]

lemma Stage.finish (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (e : Vacancy (coreMarks G c S X y) E) (sub : T ⊆ G.neighborFinset y)
    (ct : T.card = E.card + 1) (d : Division H (zone C D E) A Z)
    (size : A.card + T.card = q) {f : V → Fin b} (hf : ExactOn H Z q f)
    (avoid : ∀ v ∈ D, v ∈ A → Disjoint T (B v)) : False := by
  obtain ⟨base,lay,hn⟩ := k.vacancy e sub ct
  obtain ⟨a,pa,fix,_,_,ax,_,sz⟩ := p.paint k lay e.sub d hf.1 avoid (W := ∅) (Or.inl rfl)
    (fun _ h => (Finset.notMem_empty _ h).elim)
  apply k.minimal.hfail
  apply IsEqualColoring.equitablyColorableFin (s := s) (c := a)
  refine ⟨pa,fun i => ?_⟩
  by_cases ix : i = X
  · subst i; omega
  by_cases h : i ∈ inaccClasses G c S
  · obtain ⟨j,hj⟩ := k.names.surjective ⟨i,h⟩
    have hc := sz j
    rw [hj,hf.2] at hc
    change (colorClass a i).card + q = q + s at hc
    omega
  have hi := surplus_mem_inaccClasses k.maximum.1 k.minimal.hfail
  rw [fix _ (fun hl => h ((Finset.mem_insert.mp hl).resolve_left ix))]
  exact hn.2.2.2.2 i ix (fun he => h (he.symm ▸ hi))

lemma Stage.one (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (e : Vacancy (coreMarks G c S X y) E) (hv : v ∈ D) (miss : Misses G (C \ E) v)
    (le : (B v).card + E.card + 1 ≤ 2 * accCount G c S - 1) : False := by
  obtain ⟨T,sub,ct,avoid⟩ := k.stock (T := B v) (n := E.card + 1) (by omega)
  obtain ⟨f,hf⟩ := p.delete k hv
  have dis := p.disj k
  have nv : v ∉ C \ E := fun h => Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp h).1 hv
  have ind : Independent H (C \ E) := fun _ hi _ hj =>
    p.indep k (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1
  refine p.finish k e sub ct (A := insert v (C \ E)) ⟨?_,?_,ind.insert ?_⟩ ?_ hf ?_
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
  · rw [Finset.card_insert_of_notMem nv]
    have := p.cardC
    have := Finset.card_sdiff_add_card_eq_card (e.sub.trans p.kept)
    omega
  intro z hz ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact avoid
  exact (Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp ha).1 hz).elim

lemma Stage.contact (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hv : v ∈ D) (nv : v ∉ missing G c S (G.neighborFinset y)) :
    (N_in G C v).Nonempty := by
  by_contra hn
  refine p.one k (E := ∅) (Or.inl rfl) hv
    (fun z hz ez => hn ⟨z,mem_N_in.mpr ⟨ez,(Finset.mem_sdiff.mp hz).1⟩⟩) ?_
  rw [Finset.card_empty]
  have := k.base.toBase.many
  by_cases pos : 0 < (B v).card
  · have := (p.bound _ hv nv).small pos
    omega
  omega

lemma Stage.unmarked (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hv : v ∈ D) (hs : N_in G C v = {x}) : x ∉ coreMarks G c S X y := by
  intro hm
  refine p.one k (E := {x}) (Or.inr ⟨x,hm,rfl⟩) hv (fun _ hz e =>
    (Finset.mem_sdiff.mp hz).2 (Finset.mem_singleton.mpr (solo_only hs (Finset.mem_sdiff.mp hz).1 e))) ?_
  rw [Finset.card_singleton]
  have := p.solo_bar k hv hs
  have := k.base.toBase.many
  omega

lemma Stage.pair (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hx : x ∈ C) (hv : v ∈ D) (hw : w ∈ D) (ne : w ≠ v) (na : ¬ H.Adj w v)
    (sv : N_in G C v = {x}) (sw : N_in G C w = {x}) :
    ¬ EquitablyColorableFin (H.induce (star D x v w : Set V)) b := by
  intro hbal
  have dis := Finset.disjoint_left.mp (p.disj k)
  have nx := dis hx
  obtain ⟨f,hf⟩ := exact_of_balance (by have := k.two; omega)
    (star_card p.cardD nx hv hw ne) hbal
  have le := Finset.card_union_le (B v) (B w)
  have := p.solo_bar k hv sv
  have := p.solo_bar k hw sw
  obtain ⟨T,st,ct,avoid⟩ := k.stock (T := B v ∪ B w) (n := 1) (by omega)
  have xe := Finset.mem_sdiff.mpr ⟨hx,Finset.notMem_empty x⟩
  let A := (C \ ∅).erase x
  have sub : A ⊆ C.erase x := by simp [A]
  have ac : A ⊆ C := sub.trans (Finset.erase_subset _ _)
  have ind : Independent H A := fun _ ha _ hz => p.indep k (ac ha) (ac hz)
  have ind' := ind.insert (v := v) (fun _ hi => p.solo_misses sv _ (sub hi))
  have nw : w ∉ insert v A := fun h =>
    (Finset.mem_insert.mp h).elim ne (fun h' => dis (ac h') hw)
  have nv : v ∉ A := fun h => dis (ac h) hv
  refine p.finish k (E := ∅) (Or.inl rfl) st (by simpa using ct)
    (A := insert w (insert v A)) ⟨?_,?_,ind'.insert ?_⟩ ?_ hf ?_
  · ext i
    by_cases ix : i = x
    · subst i; exact iff_of_true (Finset.mem_union_left _ xe)
        (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl rfl)))
    by_cases iv : i = v
    · subst i; simp [zone,hv]
    by_cases iw : i = w
    · subst i; simp [zone,hw]
    simp [zone, LocalCount.star, A, ix, iv, iw]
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
    have := p.cardC
    have sz : A.card + 1 = C.card := by simpa [A] using Finset.card_erase_add_one hx
    omega
  intro i hi ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Disjoint.mono (Finset.Subset.refl _) (@fun _ h => Finset.mem_union_right _ h) avoid
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Disjoint.mono (Finset.Subset.refl _) (@fun _ h => Finset.mem_union_left _ h) avoid
  exact (dis (ac ha) hi).elim

/-! ## Comparison after a change of reserve assignment -/

/-- Only core membership is fixed off X. The reserve assignment is the one
used for restoration, which can differ from the minimizing assignment. -/
structure Comparison (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (c : V → Fin r) (S L X : Fin r) (y : V) (a g : V → Fin r) (U : Fin r) : Prop where
  place : Placement G s c S L y g S
  near : IsNearColoring G r s a S U
  fix : ∀ i ∈ (accClasses G c S).erase X, colorClass a i = colorClass g i
  reserve : ∀ w ∈ G.neighborFinset y, a w = g w
  incoming : ∀ z ∈ core a (G.neighborFinset y) X, c z ≠ X →
    z ∈ Bset G c S ∧ z ∉ missing G c S (G.neighborFinset y) ∧ ¬ IsLarge G r z

section Compare

variable {a : V → Fin r}

lemma Comparison.old (h : Comparison G s c S L X y a g U)
    (hi : Y ∈ (accClasses G c S).erase X) (nz : z ∉ G.neighborFinset y) :
    a z = Y ↔ c z = Y := by
  rw [← memC (c := a) (X := Y) (v := z),h.fix _ hi,memC,h.place.outside _ nz]

lemma Comparison.placed (h : Comparison G s c S L X y a g U)
    (k : Chosen G s b c S L X y) (hz : z ∈ G.neighborFinset y) :
    a z ∈ accClasses G c S := by
  rw [h.reserve _ hz,h.place.same]
  exact k.base.toBase.name hz

lemma Comparison.no_bar (h : Comparison G s c S L X y a g U)
    (k : Chosen G s b c S L X y) (hw : w ∈ G.neighborFinset y) :
    Misses G (colorClass a S) w := by
  rw [h.fix _ (Finset.mem_erase.mpr ⟨Ne.symm k.ne,mem_accClasses_self G c S⟩)]
  intro z hz
  exact k.base.avoid hw ((h.place.same z).mp (by rw [memC.mp hz]; exact mem_accClasses_self G c S))

lemma Comparison.pairs (h : Comparison G s c S L X y a g U)
    (k : Chosen G s b c S L X y) (hi : Y ∈ (accClasses G c S).erase S) :
    (DirectWitnesses G a Y S).card = 2 ∧
    N_in G (colorClass a Y) y = DirectWitnesses G a Y S := by
  have hs := mem_accClasses_self G c S
  have sf := h.fix S (Finset.mem_erase.mpr ⟨Ne.symm k.ne,hs⟩)
  have eq : N_in G (colorClass a Y) y = DirectWitnesses G a Y S := by
    ext z
    rw [mem_N_in]
    refine ⟨fun hz => Finset.mem_filter.mpr ⟨hz.2,h.no_bar k ((G.mem_neighborFinset ..).mpr hz.1)⟩,?_⟩
    intro hz
    obtain ⟨az,miss⟩ := Finset.mem_filter.mp hz
    refine ⟨?_,az⟩
    by_contra hn
    have nz : z ∉ G.neighborFinset y := fun he => hn ((G.mem_neighborFinset ..).mp he)
    have ms : Misses G (core c (G.neighborFinset y) S) z := by
      rw [sf,h.place.classes] at miss
      exact fun _ hz => miss _ (Finset.mem_union_left _ hz)
    have cy : c z = Y := by
      by_cases yx : Y = X
      · subst Y
        by_contra ne
        obtain ⟨bz,nt,_⟩ := h.incoming z (Finset.mem_sdiff.mpr ⟨az,nz⟩) ne
        exact nt (Finset.mem_filter.mpr ⟨bz,S,hs,ms⟩)
      exact (h.old (Finset.mem_erase.mpr ⟨yx,(Finset.mem_erase.mp hi).2⟩) nz).mp (memC.mp az)
    obtain ⟨i,ic,e⟩ := k.base.toBase.other_contact hi (mem_core.mpr ⟨cy,nz⟩)
    exact ms _ (Finset.mem_sdiff.mpr ⟨ic,fun hw =>
      k.base.avoid hw (by rw [cy]; exact (Finset.mem_erase.mp hi).2) e.symm⟩) e
  refine ⟨?_,eq⟩
  rw [← eq,← tally_N,tally_congr h.reserve,h.place.counts Y (Finset.mem_erase.mp hi).2]
  simp [slots,(Finset.mem_erase.mp hi).1]

lemma Comparison.side (h : Comparison G s c S L X y a g U)
    (eq : accClasses G a S = accClasses G c S) (nz : z ∉ G.neighborFinset y)
    (az : a z ≠ X) (cz : c z ≠ X) : z ∈ Bset G a S ↔ z ∈ Bset G c S := by
  rw [memB,memB,eq]
  apply not_congr
  constructor
  · intro ha
    have e := (h.old (Finset.mem_erase.mpr ⟨az,ha⟩) nz).mp rfl
    rwa [e]
  intro hc
  have e := (h.old (Finset.mem_erase.mpr ⟨cz,hc⟩) nz).mpr rfl
  rwa [e]

lemma Comparison.member (h : Comparison G s c S L X y a g U)
    (k : Chosen G s b c S L X y) :
    PairedFamily G r s (accClasses G c S) X y a S U := by
  have arcs : ∀ i ∈ (accClasses G c S).erase S, MoveArc G a i S := by
    intro i hi
    exact direct_arc (Finset.mem_erase.mp hi).1 (by rw [(h.pairs k hi).1]; decide)
  have reach : ∀ i ∈ accClasses G c S, Reaches G a i S := by
    intro i hi
    by_cases iS : i = S
    · subst i; exact reachesIn_refl (Finset.mem_univ _)
    exact reachesIn_step (Finset.mem_univ _) (Finset.mem_univ _) (arcs _ (Finset.mem_erase.mpr ⟨iS,hi⟩))
  obtain ⟨eq,mx⟩ := same_access k.base.toBase h.near reach
  refine ⟨⟨all_direct mx (by rw [eq]; exact arcs),?_,?_,?_,?_,by rw [eq]; exact fun _ hi => h.pairs k hi⟩,
    eq,k.best.mem.2.2⟩
  · have ny : y ∉ G.neighborFinset y := fun he => ((G.mem_neighborFinset ..).mp he).ne rfl
    have cy : c y ≠ X := fun e => memB.mp k.base.paired.2.1 (e.symm ▸ k.target)
    have ay : a y ≠ X := fun e =>
      (h.incoming _ (mem_core.mpr ⟨e,ny⟩) cy).2.1 k.base.toBase.self_missing
    exact (h.side eq ny ay cy).mpr k.base.paired.2.1
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [eq]; exact h.placed k hw⟩
  · intro w hw
    unfold inaccCount inaccClasses
    rw [eq]; exact k.base.toBase.deg hw
  rw [← tally_N,tally_congr h.reserve,h.place.counts S (mem_accClasses_self G c S)]
  simp [slots]

lemma Comparison.sub (h : Comparison G s c S L X y a g U)
    (k : Chosen G s b c S L X y) (eq : accClasses G a S = accClasses G c S) :
    Bset G a S ⊆ Bset G c S ∪ colorClass c X := by
  intro i hi
  have no : a i ∉ accClasses G c S := by rw [← eq]; exact memB.mp hi
  have nz : i ∉ G.neighborFinset y := fun hw => no (h.placed k hw)
  by_cases ix : c i = X
  · exact Finset.mem_union_right _ (memC.mpr ix)
  exact Finset.mem_union_left _ ((h.side eq nz (fun e => no (e.symm ▸ k.target)) ix).mp hi)

lemma Comparison.phi (h : Comparison G s c S L X y a g U)
    (k : Chosen G s b c S L X y) (eq : accClasses G a S = accClasses G c S) :
    Phi G (stdReserveCost G b) a S X ≤ Phi G (stdReserveCost G b) c S X := by
  let J := colorClass a X ∩ colorClass c X
  have sub : J ⊆ colorClass a X := @fun _ h => (Finset.mem_inter.mp h).1
  have sub' : J ⊆ colorClass c X := @fun _ h => (Finset.mem_inter.mp h).2
  have cost := std_cost G k.two
  have deg : ∀ i, degIn G (Bset G a S) i ≤
      degIn G (Bset G c S) i + degIn G (colorClass c X) i := by
    intro i
    rw [← degIn_union_disjoint G (CleanState.disj_X0_B0 k.target).symm]
    exact subdeg (h.sub k eq)
  unfold Phi
  rw [← Finset.sum_sdiff sub]
  have zero : ∑ i ∈ colorClass a X \ J, stdReserveCost G b i (degIn G (Bset G a S) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨ai,nj⟩ := Finset.mem_sdiff.mp hi
    by_cases iw : i ∈ G.neighborFinset y
    · have lo : G.degree i - 2*b ≤ 1 := by
        rw [k.base.toBase.deg iw,k.count]; omega
      simp [stdReserveCost,costFn,stdCost,lo]
    obtain ⟨ib,_,nl⟩ := h.incoming i (Finset.mem_sdiff.mpr ⟨ai,iw⟩)
      (fun e => nj (Finset.mem_inter.mpr ⟨ai,memC.mpr e⟩))
    apply cost.2.2
    have bd := payer_bound k.target ib
    rw [k.count] at bd
    rw [← epsInt_pos_iff] at nl
    have := deg i
    omega
  rw [zero,zero_add]
  refine le_trans (b := ∑ i ∈ J, stdReserveCost G b i (degIn G (Bset G c S) i))
    (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg sub' (fun i _ _ => cost.1 i _))
  intro i hi
  apply cost.2.1
  have hle := deg i
  have z := degIn_self_eq_zero k.maximum.1.2.1 i
  rw [memC.mp (sub' hi)] at z
  omega

lemma Comparison.retain (h : Comparison G s c S L X y a g U)
    (k : Chosen G s b c S L X y) (cx : c x = X) (ax : a x ≠ X)
    (nx : x ∉ G.neighborFinset y) : ¬ IsLarge G r x := by
  intro lg
  have mem := h.member k
  have eq := mem.2.1
  have le := k.best.second a S U mem (le_antisymm (h.phi k eq) (k.best.first a S U mem))
  have sub : (Bset G c S).filter (IsLarge G r) ⊆ (Bset G a S).filter (IsLarge G r) := by
    intro i hi
    obtain ⟨ib,il⟩ := Finset.mem_filter.mp hi
    have nw : i ∉ G.neighborFinset y := fun hw => memB.mp ib (k.base.toBase.name hw)
    have ci : c i ≠ X := fun he => memB.mp ib (he.symm ▸ k.target)
    have ai : a i ≠ X := fun he => (h.incoming _ (mem_core.mpr ⟨he,nw⟩) ci).2.2 il
    exact Finset.mem_filter.mpr ⟨(h.side eq nw ai ci).mpr ib,il⟩
  have xb : x ∈ Bset G a S := by
    rw [memB,eq]
    intro ha
    exact ax (((h.old (Finset.mem_erase.mpr ⟨ax,ha⟩) nx).mp rfl).symm.trans cx)
  have h' : x ∈ (Bset G a S).filter (IsLarge G r) := Finset.mem_filter.mpr ⟨xb,lg⟩
  rw [← Finset.eq_of_subset_of_card_le sub le] at h'
  exact memB.mp (Finset.mem_filter.mp h').1 (cx.symm ▸ k.target)

end Compare

lemma Chosen.near_sizes (k : Chosen G s b c S L X y) {a : V → Fin r}
    (place : Placement G s c S L y g S) (prop : IsProper G a)
    (fix : ∀ i ∈ (accClasses G c S).erase X, colorClass a i = colorClass g i)
    (ax : (colorClass a X).card = s) (j : Fin b)
    (named : ∀ i, (colorClass a (k.names i).1).card = s + if j = i then 1 else 0) :
    IsNearColoring G r s a S (k.names j).1 := by
  refine ⟨fun h => (Finset.mem_sdiff.mp (k.names j).2).2 (h ▸ mem_accClasses_self G c S),
    prop,?_,by rw [named]; simp,?_⟩
  · rw [fix _ (Finset.mem_erase.mpr ⟨Ne.symm k.ne,mem_accClasses_self G c S⟩)]
    exact place.near.2.2.1
  intro i si ji
  by_cases h : i ∈ accClasses G c S
  · by_cases ix : i = X
    · subst i; exact ax
    rw [fix _ (Finset.mem_erase.mpr ⟨ix,h⟩)]
    exact place.near.2.2.2.2 i si (k.base.toBase.not_l h)
  have hi : i ∈ inaccClasses G c S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
  obtain ⟨t,ht⟩ := k.names.surjective ⟨i,hi⟩
  have et : (k.names t).1 = i := congrArg Subtype.val ht
  have ne : j ≠ t := fun e => ji (by rw [e, et])
  have h' := named t
  rw [et] at h'
  simpa [ne] using h'

lemma Stage.compare (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    {a : V → Fin r} (place : Placement G s c S L y g S)
    (hn : IsNearColoring G r s a S U)
    (fix : ∀ i ∈ (accClasses G c S).erase X, colorClass a i = colorClass g i)
    (res : ∀ w ∈ G.neighborFinset y, a w = g w)
    (sv : N_in G C v = {x}) (nl : ¬ IsLarge G r v)
    (tg : ∀ i ∈ zone C D ∅, a i = X ↔ i ∈ insert v (C.erase x)) :
    Comparison G s c S L X y a g U := by
  refine ⟨place,hn,fix,res,?_⟩
  intro i hi ci
  obtain ⟨ai,ni⟩ := mem_core.mp hi
  have ib : i ∈ Bset G c S := by
    rw [memB]
    intro ha
    have ei : i ∈ colorClass a (c i) := by
      rw [fix _ (Finset.mem_erase.mpr ⟨ci,ha⟩),memC,place.outside _ ni]
    exact ci ((memC.mp ei).symm.trans ai)
  by_cases id : i ∈ D
  · have he : i = v := (Finset.mem_insert.mp ((tg _ (Finset.mem_union_right _ id)).mp ai)).resolve_right
      (fun h => ci (mem_core.mp (p.centers (Finset.mem_erase.mp h).2)).1)
    subst i
    exact ⟨ib,p.not_bad k sv,nl⟩
  exact ⟨ib,fun h => id (p.untouched h),p.removed _ ib id⟩

lemma Stage.near (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hx : x ∈ C) (hv : v ∈ D) (sv : N_in G C v = {x}) (nl : ¬ IsLarge G r v)
    {f : V → Fin b} (hf : ProperOn H (insert x (D.erase v)) f) {j : Fin b}
    (sz : ∀ i, tally (insert x (D.erase v)) f i = q + if j = i then 1 else 0)
    (move : Preserve H D R (zone C D ∅) (insert v (C.erase x)) b W)
    (clear : ∀ w ∈ W, B w = ∅) :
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
  have := p.solo_bar k hv sv
  have := k.base.toBase.many
  obtain ⟨T,st,ct,avoid⟩ := k.stock (T := B v) (n := 2) (by omega)
  obtain ⟨g,place,tx⟩ := k.base.arrange (mem_accClasses_self G c S) k.target st
    (by simpa [slots,k.ne] using ct)
  have lay : Layout G c S X y T ∅ g := ⟨place.near.2.1,st,by simpa using tx,place.same⟩
  have av : ∀ i ∈ D, i ∈ A → Disjoint T (B i) := by
    intro i hi ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact avoid
    exact (dis (Finset.mem_erase.mp h).2 hi).elim
  obtain ⟨a,prop,fixed,res,tg,size,miss,hs⟩ := p.paint k lay (Finset.empty_subset _)
    part hf av move clear
  have ac : A.card = C.card := by
    unfold A
    rw [Finset.card_insert_of_notMem (fun h => nv (Finset.mem_erase.mp h).2),Finset.card_erase_add_one hx]
  have ax : (colorClass a X).card = s := by have := p.cardC; omega
  have fix : ∀ i ∈ (accClasses G c S).erase X, colorClass a i = colorClass g i :=
    fun _ hi => fixed _ ((outside_palette (G := G) (c := c) (S := S) (X := X) _).mpr hi)
  have hn := k.near_sizes place prop fix ax j (by
    intro i
    have h := hs i
    rw [sz] at h
    omega)
  have comp := p.compare k place hn fix res sv nl tg
  have he := (comp.member k).2.1
  constructor
  · obtain ⟨cx,nx⟩ := mem_core.mp (p.centers hx)
    refine comp.retain k cx ?_ nx
    intro h
    have h' := (tg _ (Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨hx,Finset.notMem_empty _⟩))).mp h
    exact (Finset.mem_erase.mp ((Finset.mem_insert.mp h').resolve_left (Ne.symm vx))).1 rfl
  intro w hw
  have wd : w ∈ D ∧ w ∉ A := by
    rcases move with h | ⟨_,u,hu,h,_,nu,_⟩
    · rw [h] at hw; exact (Finset.notMem_empty _ hw).elim
    have wz : w = u := Finset.mem_singleton.mp (h ▸ hw)
    rw [wz]
    exact ⟨(Finset.mem_sdiff.mp hu).1,nu⟩
  have nw : a w ≠ X := fun h => wd.2 ((tg _ (Finset.mem_union_right _ wd.1)).mp h)
  have wb := (comp.side he (p.away k wd.1) nw
    (fun h => memB.mp (p.payers wd.1) (by rw [h]; exact k.target))).mpr (p.payers wd.1)
  exact (not_meets_iff_misses ..).mpr (miss _ hw)
    (Bset_meets_acc wb (by rw [he]; exact k.target))

section Swap
variable {f : V → Fin b}

lemma Stage.star_or_free (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hx : x ∈ C) (hv : v ∈ D) (sv : N_in G C v = {x}) (lg : IsLarge G r x)
    (hf : ExactOn H (D.erase v) q f)
    (all : ∀ i, 1 ≤ tally (N_in H (D.erase v) x) f i) : False := by
  have nx := Finset.disjoint_left.mp (p.disj k) hx
  have dx : degIn H D x = degIn G D x := by
    unfold degIn; congr 1; ext i; rw [mem_N_in,mem_N_in,p.same _ hx]
  have le := (subdeg (G := G) (v := x) p.payers).trans (k.bound x (p.centers hx))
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
    exact (p.near k hx hv sv nl pa (j := j) (fun i => by rw [sz i,hg.2 i])
      (W := ∅) (Or.inl rfl) (fun _ h => (Finset.notMem_empty _ h).elim)).1 lg
  have h1 := add_deg (H := H) (D.erase v) x w
  have h2 := subdeg (G := H) (v := w) (Finset.erase_subset v D)
  have h3 := p.localBound w wd
  have h4 := deg_pos hx xw.symm
  have na : ¬ H.Adj w v := by
    intro ew
    have := drop_deg hv ew
    omega
  exact p.pair k hx hv wd ne na sv (solo_of_le hx xw.symm (by omega)) hg.balanced

lemma Stage.no_large (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hx : x ∈ C) (hv : v ∈ D) (sv : N_in G C v = {x}) : ¬ IsLarge G r x := by
  intro lg
  obtain ⟨f,hf⟩ := p.delete k hv
  by_cases all : ∀ i, 1 ≤ tally (N_in H (D.erase v) x) f i
  · exact p.star_or_free k hx hv sv lg hf all
  push Not at all
  obtain ⟨i,hi⟩ := all
  have free : ∀ a ∈ N_in H (D.erase v) x, f a ≠ i := fun a ha e =>
    (not_le.mpr hi) (Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,e⟩⟩)
  have nx := Finset.disjoint_left.mp (p.disj k) hx
  obtain ⟨g,hg,sz⟩ := insert_color hf.1 (fun h => nx (Finset.mem_erase.mp h).2) i free
  have nl : ¬ IsLarge G r v := by
    have h := ore_neighbor_low k.minimal.hadm.1 (solo_edge sv).symm lg
    unfold IsLow at h; unfold IsLarge; omega
  exact (p.near k hx hv sv nl hg (j := i) (fun a => by rw [sz a,hf.2 a])
    (W := ∅) (Or.inl rfl) (fun _ h => (Finset.notMem_empty _ h).elim)).1 lg

lemma Stage.sees_all (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hb : 3 ≤ b) (hx : x ∈ C) (reg : IsRegular G r x)
    (hv : v ∈ D) (hw : w ∈ D) (nw : w ∉ R) (bw : B w = ∅) (ne : w ≠ v) (na : ¬ H.Adj w v)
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
  exact (p.near k hx hv sv nl hg (j := i) (fun a => by rw [sz a,hf.2 a]) move
    (fun t ht => by rw [Finset.mem_singleton.mp ht,bw])).2
    w (Finset.mem_singleton_self _)

lemma Stage.unrecorded (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hb : 3 ≤ b) (hx : x ∈ C) (reg : IsRegular G r x) (dx : degIn G D x = b+1)
    (hv : v ∈ D) (hw : w ∈ D) (nw : w ∉ R) (bw : B w = ∅) (ne : w ≠ v)
    (sv : N_in G C v = {x}) (sw : N_in G C w = {x}) : H.Adj w v := by
  by_contra na
  obtain ⟨f,hf⟩ := p.delete k hv
  have all := p.sees_all k hb hx reg hv hw nw bw ne na sv sw hf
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

/-! ## Deletion, shortening, and the recording rule -/

omit [DecidableRel H.Adj] in
lemma cut_nonlarge (d : Cut G H C D (coreMarks G c S X y) r b x T)
    (k : Chosen G s b c S L X y) (hv : v ∈ T) : epsInt G r v ≤ 0 := by
  have := epsInt_add_le_zero k.minimal.hadm.1 (solo_edge (d.solo _ hv))
  have := epsInt_eq_zero_iff.mpr d.regular
  omega

lemma cut_internal (d : Cut G H C D (coreMarks G c S X y) r b x T)
    (hv : v ∈ T) : degIn H T v + 1 = b := by
  have eq : N_in H T v = T.erase v := by
    ext a
    rw [mem_N_in,Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.symm.ne,h.2⟩, fun h => ⟨d.clique _ hv _ h.2 (Ne.symm h.1),h.2⟩⟩
  rw [degIn,eq,Finset.card_erase_add_one hv,d.size]

lemma Stage.bounds (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (d : Cut G H C D (coreMarks G c S X y) r b x T) :
    PortBounds H D T b (epsInt G r) ∧ OnePort (Boundary H (D \ T)) (insert x T) := by
  have le : ∀ t ∈ T, (degIn H (D \ T) t : ℤ) ≤ 1 + epsInt G r t := by
    intro t ht
    have := cut_internal d ht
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
    have := cut_nonlarge d k ht
    omega

lemma Stage.cut_misses (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (d : Cut G H C D (coreMarks G c S X y) r b x T) :
    ∀ t ∈ insert x T, Misses H (C.erase x) t := by
  intro t ht
  rcases Finset.mem_insert.mp ht with eq | ht
  · rw [eq]; exact fun _ h => p.indep k d.center (Finset.mem_erase.mp h).2
  exact p.solo_misses (d.solo _ ht)

lemma Stage.step_exists (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (d : Cut G H C D (coreMarks G c S X y) r b x T) :
    ∃ (J : SimpleGraph V) (dJ : DecidableRel J.Adj) (o : Option (PortShortening V)),
      letI : DecidableRel J.Adj := dJ
      LocalCount.Step G r b (coreMarks G c S X y) C D H J x T o := by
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

lemma cut_missed (d : Cut G H C D (coreMarks G c S X y) r b x T)
    (p : Stage G s b c S X y q C D H R B) (hw : w ∈ D \ T) :
    ∃ v ∈ T, ¬ H.Adj w v := by
  obtain ⟨f,hf⟩ := p.proper
  obtain ⟨v,hv,eq⟩ := color_onto d.size (f := f) (fun i hi j hj he =>
    byContradiction fun ne => hf _ (d.sub hi) _ (d.sub hj) (d.clique _ hi _ hj ne) he) (f w)
  exact ⟨v,hv,fun e => hf _ (Finset.mem_sdiff.mp hw).1 _ (d.sub hv) e eq.symm⟩

lemma record_contact (d : Cut G H C D (coreMarks G c S X y) r b x T)
    (p : Stage G s b c S X y q C D H R B)
    (hw : w ∈ D \ T) (h : b ≤ degIn H (insert x T) w) :
    G.Adj w x ∧ degIn H T w + 1 = b := by
  obtain ⟨v,hv,ne⟩ := cut_missed d p hw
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

lemma Stage.port_total (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (d : Cut G H C D (coreMarks G c S X y) r b x T) (ht : t ∈ T) :
    (degIn H (D \ T) t : ℤ) + (B t).card ≤ 1 + epsInt G r t := by
  have := cut_internal d ht
  have := split_deg (H := H) d.sub t
  have := (p.bound _ (d.sub ht) (p.not_bad k (d.solo _ ht))).total
  have := deg_pos d.center (solo_edge (d.solo _ ht))
  omega

lemma Stage.ports (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (d : Cut G H C D (coreMarks G c S X y) r b x T) :
    OnePort (Ports H D T B) (insert x T) := by
  have small : ∀ t ∈ T, degIn H (D \ T) t + (B t).card ≤ 1 := by
    intro i hi
    have := p.port_total k d hi
    have := cut_nonlarge d k hi
    omega
  intro i hi z w hz hw
  rcases hz with hz | ⟨it,hz⟩ <;> rcases hw with hw | ⟨it',hw⟩
  · exact (p.bounds k d).2 _ hi _ _ hz hw
  · have := small _ it'
    have := deg_pos hz.2 hz.1
    have := Finset.card_pos.mpr (show (B i).Nonempty from ⟨w,hw⟩)
    omega
  · have := small _ it
    have := deg_pos hw.2 hw.1
    have := Finset.card_pos.mpr (show (B i).Nonempty from ⟨z,hz⟩)
    omega
  exact Finset.card_le_one.mp (show (B i).card ≤ 1 by have := small _ it; omega) z hz w hw

lemma Stage.old_bar (p : Stage G s b c S X y q C D H R B)
    (h : LocalCount.Step G r b (coreMarks G c S X y) C D H J x T o)
    (hi : v ∈ D \ T) (nv : v ∉ missing G c S (G.neighborFinset y)) :
    BarBound G r b (accCount G c S) v (degIn J (D \ T) v + degIn G (C.erase x) v) (B v) := by
  have bd := p.bound _ (Finset.mem_sdiff.mp hi).1 nv
  have := h.nonincrease v hi
  have := subdeg (G := G) (v := v) (Finset.erase_subset x C)
  exact ⟨by have := bd.total; omega,fun z => by have := bd.small z; omega,bd.sign⟩

/-- At the payer port a bar replaces the incidence with the center.
Its supplier is regular, so the reserve endpoint is nonlarge. -/
lemma Stage.new_bar (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (h : LocalCount.Step G r b (coreMarks G c S X y) C D H J x T o)
    (ht : t ∈ T) (hw : w ∈ B t) (hv : v ∈ D \ T) (e : H.Adj x v) :
    BarBound G r b (accCount G c S) v (degIn J (D \ T) v + degIn G (C.erase x) v)
      (insert w (B v)) := by
  have xv := (p.same _ h.cut.center _).mp e
  have old := p.bound v (Finset.mem_sdiff.mp hv).1 (p.active k h.cut.center xv.symm)
  have slow := (p.bound t (h.cut.sub ht) (p.not_bad k (h.cut.solo _ ht))).sign w hw
  have sw : epsInt G r w ≤ 0 := by
    have := p.port_total k h.cut ht
    have := Finset.card_pos.mpr (show (B t).Nonempty from ⟨w,hw⟩)
    omega
  have sv : epsInt G r v ≤ 0 := by
    have := epsInt_add_le_zero k.minimal.hadm.1 xv
    have := epsInt_eq_zero_iff.mpr h.cut.regular
    omega
  have ba : b+1 ≤ accCount G c S := by
    have := k.base.toBase.deg (p.bars _ (h.cut.sub ht) hw)
    have := k.count
    have := accCount_add_inaccCount G c S
    unfold epsInt at sw
    omega
  have := h.nonincrease v hv
  have := drop_deg h.cut.center xv.symm
  have := Finset.card_insert_le w (B v)
  have := old.total
  refine ⟨by omega,fun _ => by omega,?_⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · omega
  exact old.sign _ hz

lemma Stage.extend (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (h : LocalCount.Step G r b (coreMarks G c S X y) C D H J x T o) :
    ∃ B', BarStep G r b (coreMarks G c S X y) C D H J x T o B B' ∧
      (∀ i ∈ D \ T, B' i ⊆ G.neighborFinset y) ∧
      ∀ i ∈ D \ T, i ∉ missing G c S (G.neighborFinset y) →
        BarBound G r b (accCount G c S) i
          (degIn J (D \ T) i + degIn G (C.erase x) i) (B' i) := by
  have one := p.ports k h.cut
  have out : ∀ i ∈ D, ∀ w ∈ B i, w ∉ D :=
    fun _ hi _ hw hd => p.away k hd (p.bars _ hi hw)
  have mem : ∀ i ∈ D \ T, B i ⊆ G.neighborFinset y :=
    fun _ hi => p.bars _ (Finset.mem_sdiff.mp hi).1
  by_cases absent : ∃ i ∈ insert x T, ∀ z, ¬ Ports H D T B i z
  · obtain ⟨i,hi,hn⟩ := absent
    exact ⟨B,⟨h,fun _ _ => Finset.Subset.refl _,out,one,
      fun _ _ _ _ => noCommon_missing hi hn⟩,mem,fun _ hi => p.old_bar h hi⟩
  by_cases bar : ∃ t ∈ T, (B t).Nonempty
  · obtain ⟨t,ht,w,hw⟩ := bar
    have hx : x ∈ insert x T := Finset.mem_insert.mpr (Or.inl rfl)
    have port : ∃ z, Ports H D T B x z := by
      by_contra hn
      exact absent ⟨x,hx,fun z hz => hn ⟨z,hz⟩⟩
    obtain ⟨v,hv⟩ := port
    have hp : Boundary H (D \ T) x v := Or.resolve_right hv
      (fun h' => Finset.disjoint_left.mp (p.disj k) h.cut.center (h.cut.sub h'.1))
    let B' := fun i => if i = v then insert w (B i) else B i
    have bw : w ∈ B' v := by simp [B']
    refine ⟨B',⟨h,?_,out,one,?_⟩,?_,?_⟩
    · intro i _ z hz
      by_cases iv : i = v
      · subst i; simp [B',hz]
      simpa [B',iv] using hz
    · intro g F _ hg
      exact noCommon_distinct one hx (Finset.mem_insert.mpr (Or.inr ht)) hv
        (Or.inr ⟨ht,hw⟩) (hg v hp.2 w bw)
    · intro i hi
      by_cases iv : i = v
      · subst i
        rw [show B' v = insert w (B v) by simp [B']]
        exact insert_sub (p.bars _ (h.cut.sub ht) hw) (mem _ hi)
      simpa [B',iv] using mem i hi
    intro i hi ni
    by_cases iv : i = v
    · subst i
      simpa [B'] using p.new_bar k h ht hw hp.2 hp.1
    simpa [B',iv] using p.old_bar h hi ni
  refine ⟨B,⟨h,fun _ _ => Finset.Subset.refl _,out,one,?_⟩,mem,fun _ hi => p.old_bar h hi⟩
  intro f F hf _ i hi
  obtain ⟨t,ht,ok⟩ := h.different f F hf i hi
  exact ⟨t,ht,fun z hz => ok _ (Or.resolve_right hz (fun a => bar ⟨t,a.1,z,a.2⟩))⟩

lemma Stage.record_sparse (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (h : LocalCount.Step G r b (coreMarks G c S X y) C D H J x T o)
    (hw : w ∈ record H D T R x b) :
    degIn J (D \ T) w ≤ 1 ∧ (0 < degIn G (C.erase x) w → 0 ≤ epsInt G r w) := by
  obtain ⟨hw,hh⟩ := Finset.mem_filter.mp hw
  by_cases hr : w ∈ R
  · exact ⟨(h.nonincrease _ hw).trans (p.sparse _ hr).1,
      fun pos => (p.sparse _ hr).2 (lt_of_lt_of_le pos (subdeg (Finset.erase_subset _ _)))⟩
  obtain ⟨hb,seen⟩ := hh.resolve_left hr
  obtain ⟨wx,wt⟩ := record_contact h.cut p hw seen
  have wd := (Finset.mem_sdiff.mp hw).1
  have sign := epsInt_add_le_zero k.minimal.hadm.1 wx
  have reg := epsInt_eq_zero_iff.mpr h.cut.regular
  have bd := (p.bound w wd (p.active k h.cut.center wx)).total
  have lost := drop_deg h.cut.center wx
  have split := split_deg (H := H) h.cut.sub w
  have gain := h.gain _ hw
  refine ⟨?_,fun _ => by omega⟩
  by_contra hn
  have bw : B w = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨v,hv,miss⟩ := cut_missed h.cut p hw
  have ne : w ≠ v := fun e => (Finset.mem_sdiff.mp hw).2 (e.symm ▸ hv)
  exact miss (p.unrecorded k hb h.cut.center h.cut.regular h.cut.degree
    (h.cut.sub hv) wd hr bw ne (h.cut.solo _ hv) (solo_of_le h.cut.center wx (by omega)))

lemma Stage.next (p : Stage G s b c S X y (q+1) C D H R B) (k : Chosen G s b c S L X y)
    (h : LocalCount.Step G r b (coreMarks G c S X y) C D H J x T o) :
    ∃ B', Stage G s b c S X y q (C.erase x) (D \ T) J (record H D T R x b) B' := by
  obtain ⟨B',ex,sub,bd⟩ := p.extend k h
  have d := h.cut
  have dw : Disjoint (insert x T) (G.neighborFinset y) := by
    rw [Finset.disjoint_left]
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (mem_core.mp (p.centers d.center)).2
    exact p.away k (d.sub hi)
  have stay : missing G c S (G.neighborFinset y) ⊆ D \ T :=
    @fun _ hi => (p.outside_cut k d hi).1
  refine ⟨B',ex.replay (p.disj k) k.two k.pal p.bars dw p.lift,
    (Finset.erase_subset _ _).trans p.centers,Finset.sdiff_subset.trans p.payers,?_,stay,?_,?_,?_,?_,
    p.old.trans h.old,fun _ hi => h.centers _ (Finset.mem_erase.mp hi).2,h.sign,?_,?_,?_,
    h.clean,fun _ hw => p.record_sparse k h hw,sub,bd⟩
  · exact @fun _ hm => Finset.mem_erase.mpr ⟨fun e => d.unmarked (e ▸ hm),p.kept hm⟩
  · intro i hi
    exact Nat.eq_zero_of_le_zero ((h.nonincrease _ (stay hi)).trans (p.isolated _ hi).le)
  · intro i hi hn
    by_cases hd : i ∈ D
    · have ht : i ∈ T := byContradiction fun he => hn (Finset.mem_sdiff.mpr ⟨hd,he⟩)
      exact fun lg => (not_lt_of_ge (cut_nonlarge d k ht)) (epsInt_pos_iff.mpr lg)
    exact p.removed _ hi hd
  · have hc := p.cardD
    rw [Nat.mul_succ] at hc
    have := Finset.card_sdiff_add_card_eq_card d.sub
    have := d.size
    omega
  · have := p.cardC; have := Finset.card_erase_add_one d.center; omega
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

lemma Stage.exhaust (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y) :
    ∃ (n : ℕ) (A Z F : Finset V) (B' : V → Finset V) (J : SimpleGraph V)
      (dJ : DecidableRel J.Adj),
      letI : DecidableRel J.Adj := dJ
      Stage G s b c S X y n A Z J F B' ∧ Exhausted G J A Z (coreMarks G c S X y) r b := by
  induction q generalizing C D H R B with
  | zero => have := p.cardC; omega
  | succ q ih =>
    by_cases h : Exhausted G H C D (coreMarks G c S X y) r b
    · exact ⟨q+1,C,D,R,B,H,inferInstance,p,h⟩
    unfold Exhausted at h
    push Not at h
    obtain ⟨x,T,d⟩ := h
    obtain ⟨J,dec,o,h'⟩ := p.step_exists k d
    let _ : DecidableRel J.Adj := dec
    obtain ⟨B',p'⟩ := p.next k h'
    exact ih (H := J) (C := _) (D := _) (R := _) (B := B') p'

lemma Stage.star_bound (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hx : x ∈ C) (reg : IsRegular G r x) (dx : degIn G D x = b+1)
    (hv : v ∈ D) (sv : N_in G C v = {x})
    (safe : ∀ a ∈ (D.erase v).erase w, N_in G C a = {x} → 3 ≤ b)
    (ha : u ∈ (D.erase v).erase w) :
    (degIn H (star D x v w) u : ℤ) ≤ (b : ℤ) + epsInt G r u := by
  obtain ⟨uv,ud⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp ha).2
  have sub : (D.erase v).erase w ⊆ D.erase v := Finset.erase_subset _ _
  have h1 := subdeg (G := H) (v := u) sub
  have h2 := subdeg (G := H) (v := u) (Finset.erase_subset v D)
  have h3 := p.internal _ ud
  unfold LocalCount.star
  by_cases e : H.Adj u x
  · have ux := ((p.same _ hx _).mp e.symm).symm
    have := epsInt_add_le_zero k.minimal.hadm.1 ux
    have := epsInt_eq_zero_iff.mpr reg
    have := p.localBound _ ud
    have := deg_pos hx ux
    have := add_deg (H := H) ((D.erase v).erase w) x u
    by_contra hn
    have su := solo_of_le hx ux (by omega)
    have hb := safe _ ha su
    have nr : u ∉ R := by
      intro hu
      have := (p.sparse _ hu).1
      have := (p.sparse _ hu).2 (deg_pos hx ux)
      omega
    have bu : B u = ∅ := by
      have := (p.bound _ ud (p.active k hx ux)).total
      exact Finset.card_eq_zero.mp (by omega)
    have := drop_deg hv (p.unrecorded k hb hx reg dx hv ud nr bu uv sv su)
    omega
  have le : degIn H (insert x ((D.erase v).erase w)) u ≤ degIn H ((D.erase v).erase w) u := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨ez,hz⟩ := mem_N_in.mp hz
    exact mem_N_in.mpr ⟨ez,(Finset.mem_insert.mp hz).resolve_left (fun he => e (he ▸ ez))⟩
  omega

lemma Stage.star_balance (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hx : x ∈ C) (reg : IsRegular G r x) (dx : degIn G D x = b+1)
    (hv : v ∈ D) (hw : w ∈ D) (ne : w ≠ v)
    (sv : N_in G C v = {x}) (sw : N_in G C w = {x})
    (safe : ∀ a ∈ (D.erase v).erase w, N_in G C a = {x} → 3 ≤ b) :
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
    fun _ ha => p.star_bound k hx reg dx hv sv safe ha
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

/-! ## Independent solos when the payer palette has two names -/

lemma Stage.independent_two (p : Stage G s 2 c S X y q C D H R B)
    (k : Chosen G s 2 c S L X y)
    (endp : Exhausted G H C D (coreMarks G c S X y) r 2) (hx : x ∈ C)
    (reg : IsRegular G r x) (dx : degIn G D x = 3)
    (all : ∀ y ∈ N_in G D x, N_in G C y = {x}) :
    Independent H (N_in G D x) := by
  intro a ha z hz e
  have sub : ({a,z} : Finset V) ⊆ N_in G D x :=
    insert_sub ha (Finset.singleton_subset_iff.mpr hz)
  refine endp x {a,z} ⟨hx,p.unmarked k (mem_N_in.mp ha).2 (all _ ha),reg,dx,
    Finset.card_pair e.ne,@fun _ h => (mem_N_in.mp (sub h)).2,fun _ h => all _ (sub h),?_⟩
  intro i hi j hj ne
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (ne rfl).elim
  · exact e
  · exact e.symm
  exact (ne rfl).elim

lemma Stage.all_three (p : Stage G s 2 c S X y q C D H R B)
    (k : Chosen G s 2 c S L X y)
    (endp : Exhausted G H C D (coreMarks G c S X y) r 2) (hx : x ∈ C)
    (reg : IsRegular G r x) (dx : degIn G D x = 3)
    (all : ∀ y ∈ N_in G D x, N_in G C y = {x}) : False := by
  have ind := p.independent_two k endp hx reg dx all
  have eq : N_in H D x = N_in G D x := by
    ext a; rw [mem_N_in,mem_N_in,p.same _ hx]
  obtain ⟨f,hf⟩ := p.proper
  obtain ⟨a,ha,z,hz,ne,na,bal⟩ := b2_three_solos_balance k.minimal p.cardD p.ore p.clean hf
    (Finset.disjoint_left.mp (p.disj k) hx) eq dx ind
  exact p.pair k hx (mem_N_in.mp ha).2 (mem_N_in.mp hz).2 ne na (all _ ha) (all _ hz) bal

lemma Stage.few (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (endp : Exhausted G H C D (coreMarks G c S X y) r b) (hx : x ∈ C)
    (nm : x ∉ coreMarks G c S X y) (reg : IsRegular G r x) (dx : degIn G D x = b+1) :
    degIn G (singles G C D) x < b := by
  by_contra hn
  have ge : b ≤ (N_in G (singles G C D) x).card := le_of_not_gt hn
  obtain ⟨T,sub,ct⟩ := take_card ge
  have solos := fun i (hi : i ∈ T) => (single_at hx).mp (sub hi)
  have pair : ∃ v ∈ T, ∃ w ∈ T, w ≠ v ∧ ¬ H.Adj w v := by
    by_contra no
    exact endp x T ⟨hx,nm,reg,dx,ct,@fun _ hi => (solos _ hi).1,fun _ hi => (solos _ hi).2,
      fun a ha z hz ne => byContradiction fun h => no ⟨z,hz,a,ha,ne,h⟩⟩
  obtain ⟨v,tv,w,tw,ne,na⟩ := pair
  obtain ⟨hv,sv⟩ := solos v tv
  obtain ⟨hw,sw⟩ := solos w tw
  apply p.pair k hx hv hw ne na sv sw
  refine p.star_balance k hx reg dx hv hw ne sv sw ?_
  intro a ha sa
  by_contra lt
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
  exact p.all_three k endp hx reg dx all

lemma Stage.recipient (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (hx : x ∈ C \ emptyCenters G C D) :
    x ∉ coreMarks G c S X y ∧ ¬ IsLarge G r x ∧ degIn G D x ≤ b+1 := by
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  have pos : 0 < degIn G (singles G C D) x :=
    Nat.pos_of_ne_zero (fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩))
  obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
  obtain ⟨hv,sv⟩ := (single_at hx).mp hv
  have nm := p.unmarked k hv sv
  have nl := p.no_large k hx hv sv
  have bd := k.center (p.centers hx) nm
  have := subdeg (G := G) (v := x) p.payers
  refine ⟨nm,nl,?_⟩
  rw [← epsInt_pos_iff] at nl
  omega

lemma Stage.weight (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (endp : Exhausted G H C D (coreMarks G c S X y) r b)
    (hx : x ∈ C \ emptyCenters G C D) :
    degIn G D x + degIn G (singles G C D) x ≤ 2*b := by
  obtain ⟨nm,nl,bd⟩ := p.recipient k hx
  have hc := (Finset.mem_sdiff.mp hx).1
  by_cases sm : degIn G D x ≤ b
  · have le : degIn G (singles G C D) x ≤ degIn G D x := subdeg (Finset.filter_subset _ _)
    omega
  have reg := k.center (p.centers hc) nm
  have := subdeg (G := G) (v := x) p.payers
  rw [← epsInt_pos_iff] at nl
  have dx : degIn G D x = b+1 := le_antisymm bd (by omega)
  have := p.few k endp hc nm (epsInt_eq_zero_iff.mp (by omega)) dx
  omega

/-! ## Fractional count at exhaustion -/

lemma half_bound (hx : x ∈ C) (sub : A ⊆ D) :
    (∑ v ∈ N_in G A x, (1 : ℚ) / degIn G C v) ≤
      ((degIn G D x : ℚ) + degIn G (singles G C D) x) / 2 := by
  let N := N_in G D x
  let M := N_in G (singles G C D) x
  let f := fun v => (1 : ℚ) / degIn G C v
  have incl : N_in G A x ⊆ N :=
    @fun _ h => mem_N_in.mpr ⟨(mem_N_in.mp h).1,sub (mem_N_in.mp h).2⟩
  have mn : M ⊆ N := @fun _ h => mem_N_in.mpr ⟨(mem_N_in.mp h).1,
    (Finset.mem_filter.mp (mem_N_in.mp h).2).1⟩
  have le : ∑ v ∈ N_in G A x, f v ≤ ∑ v ∈ N, f v :=
    Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have unit : ∑ v ∈ M, f v = ∑ _v ∈ M, (1 : ℚ) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have one : degIn G C v = 1 := (Finset.mem_filter.mp (mem_N_in.mp hv).2).2
    simp [f,one]
  have half : ∑ v ∈ N \ M, f v ≤ ∑ _v ∈ N \ M, (1 : ℚ) / 2 := by
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨vn,nm⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨e,vd⟩ := mem_N_in.mp vn
    have pos := deg_pos hx e.symm
    have ne : degIn G C v ≠ 1 := fun he => nm
      (mem_N_in.mpr ⟨e,Finset.mem_filter.mpr ⟨vd,he⟩⟩)
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ degIn G C v by omega))
  have eq : ((N \ M).card : ℚ) + M.card = N.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card mn
  change (∑ v ∈ N_in G A x, f v) ≤ ((N.card : ℚ) + M.card) / 2
  rw [← Finset.sum_sdiff mn,unit,Finset.sum_const,nsmul_eq_mul] at le
  rw [Finset.sum_const,nsmul_eq_mul] at half
  linarith only [le,half,eq]

lemma Stage.load (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (endp : Exhausted G H C D (coreMarks G c S X y) r b) (hx : x ∈ C) :
    ∑ v ∈ N_in G (D \ missing G c S (G.neighborFinset y)) x, (1 : ℚ) / degIn G C v ≤ b := by
  have le : degIn G D x + degIn G (singles G C D) x ≤ 2*b := by
    by_cases h : x ∈ emptyCenters G C D
    · have hz : degIn G (singles G C D) x = 0 := (Finset.mem_filter.mp h).2
      rw [hz,add_zero]
      exact (subdeg p.payers).trans (k.bound x (p.centers hx))
    exact p.weight k endp (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  refine le_trans (half_bound (G := G) (D := D) (A := D \ missing G c S (G.neighborFinset y))
    hx Finset.sdiff_subset) ?_
  have h : (degIn G D x : ℚ) + degIn G (singles G C D) x ≤ 2 * (b : ℚ) := by exact_mod_cast le
  linarith only [h]

lemma Stage.count (p : Stage G s b c S X y q C D H R B) (k : Chosen G s b c S L X y)
    (endp : Exhausted G H C D (coreMarks G c S X y) r b) :
    (D \ missing G c S (G.neighborFinset y)).card ≤ b * C.card := by
  let A := D \ missing G c S (G.neighborFinset y)
  let f := fun v => (1 : ℚ) / degIn G C v
  have one : ∀ v ∈ A, (degIn G C v : ℚ) * f v = 1 := by
    intro v hv
    obtain ⟨hd,nm⟩ := Finset.mem_sdiff.mp hv
    have hn : (degIn G C v : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (p.contact k hd nm)).ne'
    unfold f
    rw [← mul_div_assoc,mul_one,div_self hn]
  have upper : (∑ x ∈ C, ∑ v ∈ N_in G A x, f v) ≤ ∑ _x ∈ C, (b : ℚ) :=
    Finset.sum_le_sum (fun _ hx => p.load k endp hx)
  rw [incidence G A C f,Finset.sum_congr rfl one,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm] at upper
  exact_mod_cast upper

/-- Lemma 13.2. If the terminal value of q is two, the same calculation
uses the empty sum and forces every remaining payer to be in I. -/
theorem corecount (k : Chosen G s b c S L X y) :
    2*b+1 ≤ (missing G c S (G.neighborFinset y)).card := by
  obtain ⟨q,C,D,R,B,H,dec,p,endp⟩ := k.initial.exhaust k
  let _ : DecidableRel H.Adj := dec
  have le := p.count k endp
  have size := p.cardD
  rw [← p.cardC,Nat.mul_add] at size
  have := Finset.card_sdiff_add_card_eq_card p.untouched
  omega

/-! ## The two odd shores -/

theorem shores (k : Chosen G s b c S L X y) :
    let I := missing G c S (G.neighborFinset y)
    I.card = 2*b+1 ∧ (G.neighborFinset y).card = 2 * accCount G c S - 1 ∧
    (∀ v ∈ I, G.neighborFinset v = G.neighborFinset y) ∧
    (∀ w ∈ G.neighborFinset y, G.neighborFinset w = I) := by
  have up := k.base.upper
  rw [k.count] at up
  have size := le_antisymm up (corecount k)
  refine ⟨size,by have := k.base.toBase.reserve_size; omega,fun _ h => k.base.neighbors h,?_⟩
  intro w hw
  exact tight (@fun _ hv => (G.mem_neighborFinset ..).mpr
    ((G.mem_neighborFinset ..).mp (k.base.sees hv hw)).symm)
    (by rw [k.base.toBase.deg hw,k.count,size])

/-- Saturation identifies the support as well as the isomorphism type. -/
theorem shores_component {m : ℕ} (ore : HasOreDegreeLe G (2*r))
    (hm : W.card = m) (hi : I.card = 2*r-m) (pos : 1 ≤ m) (lt : m ≤ 2*r-1)
    (cross : ∀ w ∈ W, G.neighborFinset w = I) :
    ∃ K : G.ConnectedComponent, K.supp = ((W ∪ I : Finset V) : Set V) ∧
      Nonempty (G.induce K.supp ≃g completeBipartiteGraph (Fin m) (Fin (2*r-m))) := by
  let e : Fin m ≃ W := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hm])).symm
  let l : Fin (2*r-m) ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hi])).symm
  have edge : ∀ i j, G.Adj (e i).1 (l j).1 := by
    intro i j
    rw [← mem_neighborFinset,cross _ (e i).2]
    exact (l j).2
  let f : completeBipartiteGraph (Fin m) (Fin (2*r-m)) →g G :=
    { toFun := Sum.elim (fun i => (e i).1) (fun j => (l j).1)
      map_rel' := by
        rintro (i | j) (a | d) he
        · simp at he
        · exact edge i d
        · exact (edge a j).symm
        · simp at he }
  have inj : Function.Injective f := by
    rintro (i | j) (a | d) he
    · exact congrArg Sum.inl (e.injective (Subtype.ext he))
    · exact ((edge i d).ne he).elim
    · exact ((edge a j).ne he.symm).elim
    · exact congrArg Sum.inr (l.injective (Subtype.ext he))
  have nz : 0 < 2*r-m := by omega
  obtain ⟨K,supp,iso⟩ := saturated_subgraph_is_component ore
    (completeBipartiteGraph_connected pos nz)
    (by rintro (i | j)
        · rw [degree_completeBipartiteGraph_inl]; exact nz
        · rw [degree_completeBipartiteGraph_inr]; exact pos)
    (by rintro (i | j) (a | d) he
        · simp at he
        · rw [degree_completeBipartiteGraph_inl,degree_completeBipartiteGraph_inr]; omega
        · rw [degree_completeBipartiteGraph_inr,degree_completeBipartiteGraph_inl]; omega
        · simp at he) f inj
  refine ⟨K,?_,iso⟩
  rw [supp]
  ext v
  rw [Finset.mem_coe,Finset.mem_union]
  constructor
  · rintro ⟨i | j,rfl⟩
    · exact Or.inl (e i).2
    exact Or.inr (l j).2
  rintro (hv | hv)
  · obtain ⟨i,eq⟩ := e.surjective ⟨v,hv⟩
    exact ⟨Sum.inl i,congrArg Subtype.val eq⟩
  obtain ⟨j,eq⟩ := l.surjective ⟨v,hv⟩
  exact ⟨Sum.inr j,congrArg Subtype.val eq⟩

lemma Chosen.shore_sizes (k : Chosen G s b c S L X y) :
    Odd (2 * accCount G c S - 1) ∧ 1 ≤ 2 * accCount G c S - 1 ∧
      2 * accCount G c S - 1 ≤ 2*r - 1 ∧ 2*r - (2 * accCount G c S - 1) = 2*b + 1 := by
  have := k.base.toBase.many
  have := k.count
  have := accCount_add_inaccCount G c S
  exact ⟨⟨accCount G c S - 1,by omega⟩,by omega,by omega,by omega⟩

/-- The component on the reserve and the payers missing a core. -/
theorem Chosen.component (k : Chosen G s b c S L X y) :
    ∃ K : G.ConnectedComponent,
      K.supp = ((G.neighborFinset y ∪ missing G c S (G.neighborFinset y) : Finset V) : Set V) ∧
      Nonempty (G.induce K.supp ≃g
        completeBipartiteGraph (Fin (2 * accCount G c S - 1)) (Fin (2*b + 1))) := by
  obtain ⟨hc,hw,_,cross⟩ := shores k
  obtain ⟨_,pos,lt,eq⟩ := k.shore_sizes
  obtain ⟨K,supp,iso⟩ := shores_component k.minimal.hadm.1 hw (hc.trans eq.symm) pos lt cross
  rw [eq] at iso
  exact ⟨K,supp,iso⟩

theorem Chosen.contradiction (k : Chosen G s b c S L X y) : False := by
  obtain ⟨K,_,iso⟩ := k.component
  obtain ⟨odd,pos,lt,eq⟩ := k.shore_sizes
  apply k.minimal.hadm.2 K
  refine Or.inr ⟨2 * accCount G c S - 1,odd,pos,lt,?_⟩
  rw [eq]
  exact iso

theorem min_counterexample_false_of_paired
    {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ}
    (hmin : IsMinCounterexample r s G)
    (hpaired : ∃ c₀ iS₀ iL₀ y, IsPairedConfig G r s c₀ iS₀ iL₀ y)
    (hopen_term : ∀ c iS iL X, IsOpenColoring G r s c iS iL →
      X ∈ (accClasses G c iS).erase iS → IsTerminal G c iS X)
    (hwitness_open : ∀ c iS iL X, IsOpenColoring G r s c iS iL →
      X ∈ (accClasses G c iS).erase iS →
      2 ≤ ((DirectWitnesses G c X iS).filter (fun w =>
        G.degree w = 2 * inaccCount G c iS + 1 ∧
        ∀ U ∈ ((accClasses G c iS).erase iS).erase X,
          ∀ w' ∈ DirectWitnesses G c U iS, ¬ G.Adj w w')).card)
    (hwitness_sole : ∀ c iS iL P, HasMaxAccess G r s c iS iL →
      3 ≤ accCount G c iS → P ∈ (accClasses G c iS).erase iS →
      (∀ U ∈ ((accClasses G c iS).erase iS).erase P, ¬ MoveArc G c U iS) →
      ∀ U ∈ ((accClasses G c iS).erase iS).erase P,
        2 ≤ ((DirectWitnesses G c U P).filter (fun w =>
          G.degree w = 2 * inaccCount G c iS + 2)).card)
    (hA0_cost : ∀ (acc₀ : Finset (Fin r)) (iS₀ X : Fin r) (y : V) (c₀ : V → Fin r) (iL₀ : Fin r),
      PairedSubfamily G r s acc₀ iS₀ X y c₀ c₀ iL₀ →
      (let f := stdReserveCost G (inaccCount G c₀ iS₀);
       (∀ c' iL', PairedSubfamily G r s acc₀ iS₀ X y c₀ c' iL' → Phi G f c₀ iS₀ X ≤ Phi G f c' iS₀ X) ∧
       (∀ c' iL', PairedSubfamily G r s acc₀ iS₀ X y c₀ c' iL' →
         Phi G f c' iS₀ X = Phi G f c₀ iS₀ X →
         largePayerCount G r c' iS₀ ≤ largePayerCount G r c₀ iS₀) ∧
       (∀ c' iL', PairedSubfamily G r s acc₀ iS₀ X y c₀ c' iL' →
         Phi G f c' iS₀ X = Phi G f c₀ iS₀ X →
         largePayerCount G r c' iS₀ = largePayerCount G r c₀ iS₀ →
         excBicliqueCount G c₀ iS₀ ≤ excBicliqueCount G c' iS₀)) →
      IsClean G c₀ iS₀ →
      ∃ red : ExhaustiveReduction G s c₀ iS₀ X,
        ∑ x ∈ red.F.filter (fun x => 2 ≤ G.degree x - 2 * inaccCount G c₀ iS₀),
          KKOre.Poly.P_val false (inaccCount G c₀ iS₀)
            (G.degree x - 2 * inaccCount G c₀ iS₀)
            (G.degree x - 2 * inaccCount G c₀ iS₀)
            (degIn G (Bset G c₀ iS₀) x) ≤ 0) :
    False := by
  obtain ⟨c₀,S₀,L₀,y,h₀⟩ := hpaired
  have two := accCount_ge_two hmin h₀.1.1
  have pos : 0 < ((accClasses G c₀ S₀).erase S₀).card := by
    have := Finset.card_erase_add_one (mem_accClasses_self G c₀ S₀)
    unfold accCount at two
    omega
  obtain ⟨X,hx⟩ := Finset.card_pos.mp pos
  obtain ⟨c,S,L,_,_,best⟩ := select_best h₀ hx
  have clean := best.clean hmin hopen_term
  have k : Base G s c S L y := ⟨hmin,best.mem.1,clean⟩
  obtain ⟨member,opt⟩ := best.restrict
  obtain ⟨red,hc⟩ := hA0_cost _ _ _ _ _ _ member opt clean
  have chosen : Chosen G s (inaccCount G c S) c S L X y :=
    ⟨⟨k,free k hwitness_open hwitness_sole⟩,rfl,best,corebound k best.mem.2.2 red hc⟩
  exact chosen.contradiction

end

end KKOre.Reserve
