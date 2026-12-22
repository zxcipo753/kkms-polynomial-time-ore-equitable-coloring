module

public import KKOre.Cone

@[expose] public section

open SimpleGraph Classical KKOre.SpecGate
namespace KKOre.Full
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {S Q T : Finset V}
  {r s : ℕ} {c f : V → Fin r} {x y z v w : V}

set_option maxHeartbeats 1600000

def Equal (G : SimpleGraph V) (S : Finset V) (c : V → Fin r) :=
  Part G S c ∧ Flat (mass S c)

-- An arrow x → y records that y is the only neighbor of x with color c y.
def Solo (G : SimpleGraph V) (S : Finset V) (c : V → Fin r) (x y : V) :=
  G.Adj x y ∧ ∀ z ∈ S, G.Adj x z → c z = c y → z = y

lemma changed (sub : Q ⊆ S) (h : ∀ v ∈ S \ Q, c v = f v) (i : Fin r) :
    mass S f i + mass Q c i = mass S c i + mass Q f i := by
  have a := mass_add (away S Q) c i
  have b := mass_add (away S Q) f i
  rw [sdiff_join sub,mass_agree h] at a
  rw [sdiff_join sub] at b
  omega

lemma transfer_one (fl : Flat (mass S c)) (hp : Part G S f)
    {a b : Fin r} (ab : a ≠ b)
    (eq : ∀ i, mass S f i + (if a = i then 1 else 0) =
      mass S c i + (if b = i then 1 else 0)) : Near G S r := by
  refine ⟨f,hp,mass S c a,a,b,ab,?_,?_,fun i ia ib => ?_⟩
  · simpa [Ne.symm ab] using eq a
  · simpa [ab,fl b a] using eq b
  simpa [Ne.symm ia,Ne.symm ib,fl i a] using eq i

lemma seen (h : Equal G S c) (no : ¬ Near G S r) (hx : x ∈ S)
    (i : Fin r) (hi : c x ≠ i) : ∃ y ∈ S, G.Adj x y ∧ c y = i := by
  by_contra! hn
  let g := Function.update c x i
  have a : g x = i := Function.update_self _ _ _
  have b : ∀ y, y ≠ x → g y = c y := fun _ ne => Function.update_of_ne ne _ _
  have hg : Part G S g := by
    intro y hy z hz e
    by_cases yx : y = x
    · subst y
      rw [a,b z (Ne.symm e.ne)]
      exact Ne.symm (hn z hz e)
    by_cases zx : z = x
    · subst z
      rw [a,b y e.ne]
      exact hn _ hy e.symm
    rw [b _ yx,b _ zx]
    exact h.1 _ hy _ hz e
  refine no (transfer_one h.2 hg hi ?_)
  intro j
  have t := changed (Finset.singleton_subset_iff.mpr hx)
    (c := c) (f := g) (fun _ he => (b _ (fun eq =>
      (Finset.mem_sdiff.mp he).2 (Finset.mem_singleton.mpr eq))).symm) j
  rw [mass_single,mass_single,a] at t
  exact t

-- If two nonadjacent vertices point to v, give them the color of v
-- and give v the old color of x. Unless that color remains blocked
-- this changes the sizes of exactly two classes by one.
lemma fold_pair (h : Equal G S c) (no : ¬ Near G S r) (hv : v ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (sx : Solo G S c x v)
    (sy : Solo G S c y v) (na : ¬ G.Adj x y) :
    ∃ w ∈ S, G.Adj v w ∧ c w = c x ∧ w ≠ x ∧ w ≠ y := by
  by_contra! bad
  let A := ({v,x,y} : Finset V)
  let g := fun u => if u = v then c x else if u ∈ A then c v else c u
  have gx : g x = c v := by simp [g,A,sx.1.ne]
  have gy : g y = c v := by simp [g,A,sy.1.ne]
  have gv : g v = c x := by simp [g]
  have xv := h.1 _ hx _ hv sx.1
  have yv := h.1 _ hy _ hv sy.1
  have sub : A ⊆ S := by simp [A, Finset.insert_subset_iff, hv, hx, hy]
  have out : ∀ u, u ∉ A → g u = c u := by
    intro u hu
    have uv : u ≠ v := fun e => hu (Finset.mem_insert.mpr (Or.inl e))
    simp [g,uv,hu]
  have fit : ∀ u ∈ A, ∀ w ∈ S, G.Adj u w → g u ≠ g w := by
    intro u hu w hw a
    by_cases wn : w ∈ A
    · simp only [A,Finset.mem_insert,Finset.mem_singleton] at hu wn
      rcases hu with rfl|rfl|rfl <;> rcases wn with rfl|rfl|rfl
      · exact (a.ne rfl).elim
      · rw [gv,gx]; exact xv
      · rw [gv,gy]; exact xv
      · rw [gx,gv]; exact Ne.symm xv
      · exact (a.ne rfl).elim
      · exact (na a).elim
      · rw [gy,gv]; exact Ne.symm xv
      · exact (na a.symm).elim
      exact (a.ne rfl).elim
    rw [out _ wn]
    simp only [A,Finset.mem_insert,Finset.mem_singleton,not_or] at wn
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · rw [gv]; exact fun e => wn.2.2 (bad _ hw a e.symm wn.2.1)
    · rw [gx]; exact fun e => wn.1 (sx.2 _ hw a e.symm)
    rw [gy]; exact fun e => wn.1 (sy.2 _ hw a e.symm)
  have pg : Part G S g := by
    intro u hu w hw a
    by_cases un : u ∈ A
    · exact fit _ un _ hw a
    by_cases wn : w ∈ A
    · exact Ne.symm (fit _ wn _ hu a.symm)
    rw [out _ un,out _ wn]
    exact h.1 _ hu _ hw a
  refine no (transfer_one h.2 pg yv ?_)
  intro i
  have t := changed sub (c := c) (f := g) (fun _ hu => (out _ (Finset.mem_sdiff.mp hu).2).symm) i
  have nv : v ∉ ({x,y} : Finset V) := by simp [Ne.symm sx.1.ne,Ne.symm sy.1.ne]
  have nx : x ∉ ({y} : Finset V) := by simp [ne]
  unfold A at t
  rw [mass_insert nv,mass_insert nx,mass_insert nv,mass_insert nx,gv,gx,
    mass_single,mass_single,gy] at t
  omega

lemma flip (h : Equal G S c) (hx : x ∈ S) (hy : y ∈ S)
    (sx : Solo G S c x y) (sy : Solo G S c y x) :
    ∃ f, Equal G S f ∧ f x = c y ∧ f y = c x ∧ ∀ z, z ≠ x → z ≠ y → f z = c z := by
  let g := fun z => if z = x then c y else if z = y then c x else c z
  have gx : g x = c y := by simp [g]
  have gy : g y = c x := by simp [g,sy.1.ne]
  have out : ∀ z, z ≠ x → z ≠ y → g z = c z := fun z a b => by simp [g,a,b]
  have a : ∀ z ∈ S, G.Adj x z → g x ≠ g z := by
    intro z hz e
    rw [gx]
    by_cases zy : z = y
    · rw [zy,gy]; exact h.1 _ hy _ hx sy.1
    rw [out _ (Ne.symm e.ne) zy]
    exact fun eq => zy (sx.2 _ hz e eq.symm)
  have b : ∀ z ∈ S, G.Adj y z → g y ≠ g z := by
    intro z hz e
    rw [gy]
    by_cases zx : z = x
    · rw [zx,gx]; exact h.1 _ hx _ hy sx.1
    rw [out _ zx (Ne.symm e.ne)]
    exact fun eq => zx (sy.2 _ hz e eq.symm)
  have m : mass S g = mass S c := by
    funext i
    have t := changed (by simp [Finset.insert_subset_iff, hx, hy] : ({x,y} : Finset V) ⊆ S) (f := g) (c := c)
      (by intro u hu; simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
        not_or] at hu; exact (out u hu.2.1 hu.2.2).symm) i
    have eq : mass {x,y} g i = mass {x,y} c i := by
      rw [mass_insert (by simp [sx.1.ne] : x ∉ ({y} : Finset V)),mass_insert (by
        simp [sx.1.ne] : x ∉ ({y} : Finset V)),gx]
      rw [mass_single,mass_single,gy,Nat.add_comm]
    rw [eq] at t
    omega
  refine ⟨g,⟨?_,by rw [m]; exact h.2⟩,gx,gy,out⟩
  intro v hv w hw e
  by_cases vx : v = x
  · subst v; exact a _ hw e
  by_cases vy : v = y
  · subst v; exact b _ hw e
  by_cases wx : w = x
  · subst w; exact Ne.symm (a _ hv e.symm)
  by_cases wy : w = y
  · subst w; exact Ne.symm (b _ hv e.symm)
  rw [out _ vx vy,out _ wx wy]
  exact h.1 _ hv _ hw e

section
variable [Fintype V] [DecidableRel G.Adj]

def Cap (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : ℕ) :=
  ∀ v ∈ S, degIn G S v ≤ r

lemma sees_all (h : Equal G S c) (no : ¬ Near G S r) (hv : v ∈ S) :
    (N_in G S v).image c = Finset.univ.erase (c v) := by
  ext i
  rw [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨h.1 _ (adj_in.mp hw).2 _ hv (adj_in.mp hw).1.symm,Finset.mem_univ _⟩
  rintro ⟨n,_⟩
  obtain ⟨w,hw,a,e⟩ := seen h no hv _ (Ne.symm n)
  exact ⟨w,adj_in.mpr ⟨a,hw⟩,e⟩

lemma count_seen (h : Equal G S c) (no : ¬ Near G S r) (hv : v ∈ S) :
    ((N_in G S v).image c).card+1 = r := by
  rw [sees_all h no hv,Finset.card_erase_add_one (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin]

lemma min_deg (h : Equal G S c) (no : ¬ Near G S r) (hv : v ∈ S) :
    r ≤ degIn G S v + 1 := by
  rw [← count_seen h no hv]
  exact Nat.add_le_add_right Finset.card_image_le _

lemma low_solo (h : Equal G S c) (no : ¬ Near G S r) (hv : v ∈ S)
    (lo : degIn G S v < r) (hx : x ∈ S) (a : G.Adj v x) : Solo G S c v x := by
  have d := count_seen h no hv
  have inj : Set.InjOn c (↑(N_in G S v) : Set V) := Finset.card_image_iff.mp
    (le_antisymm Finset.card_image_le (by unfold degIn at lo; omega))
  exact ⟨a,fun _ hz e eq => inj (adj_in.mpr ⟨e,hz⟩) (adj_in.mpr ⟨a,hx⟩) eq⟩

omit [Fintype V] in
lemma erase_repeat {A : Finset V} (_hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (e : c x = c y) : (A.erase x).image c = A.image c := by
  refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _)) ?_
  intro i hi
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
  by_cases zx : z = x
  · subst z
    exact Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨Ne.symm ne,hy⟩,e.symm⟩
  exact Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨zx,hz⟩,rfl⟩

lemma unique_rest (h : Equal G S c) (no : ¬ Near G S r) (cap : Cap G S r) (hv : v ∈ S)
    (hx : x ∈ N_in G S v) (hy : y ∈ N_in G S v) (ne : x ≠ y) (e : c x = c y) :
    Set.InjOn c (↑((N_in G S v).erase x) : Set V) := by
  apply Finset.card_image_iff.mp
  refine le_antisymm Finset.card_image_le ?_
  rw [erase_repeat hx hy ne e]
  have d := cap _ hv
  have := count_seen h no hv
  have := Finset.card_erase_add_one hx
  unfold degIn at d
  omega

lemma cap_of_ore (hr : 3 ≤ r) (h : Equal G S c) (no : ¬ Near G S r)
    (ho : Ore G S r) : Cap G S r := by
  intro v hv
  by_contra! high
  let A := N_in G S v
  have inc : ∀ x ∈ A, Solo G S c x v := by
    intro x hx
    obtain ⟨a,hs⟩ := adj_in.mp hx
    exact low_solo h no hs (by have := ho v hv _ hs a; omega) hv a.symm
  have long : ∀ x ∈ A, 3 ≤ mass A c (c x) := by
    intro x hx
    have card : degIn G S x < r := by
      obtain ⟨e,m⟩ := adj_in.mp hx
      have := ho v hv x m e
      omega
    have pair : ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y := by
      by_contra! bad
      have sub : A.erase x ⊆ N_in G S x := fun y hy => adj_in.mpr
        ⟨bad _ (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1,
          (adj_in.mp (Finset.mem_erase.mp hy).2).2⟩
      have := Finset.card_le_card sub
      have := Finset.card_erase_add_one hx
      change r < A.card at high
      unfold degIn at card
      omega
    obtain ⟨y,hy,ny,na⟩ := pair
    obtain ⟨w,hw,a,e,wx,_⟩ := fold_pair h no hv (adj_in.mp hx).2 (adj_in.mp hy).2
      (Ne.symm ny) (inc x hx) (inc y hy) na
    have wa : w ∈ A := adj_in.mpr ⟨a,hw⟩
    obtain ⟨z,hz,b,ez,zx,zw⟩ := fold_pair h no hv (adj_in.mp hx).2 hw (Ne.symm wx)
      (inc x hx) (inc w wa) (fun q => h.1 _ (adj_in.mp hx).2 _ hw q e.symm)
    have sub : ({z,w,x} : Finset V) ⊆ A.filter (fun u => c u = c x) := by
      exact Finset.insert_subset (Finset.mem_filter.mpr ⟨adj_in.mpr ⟨b,hz⟩,ez⟩)
        (Finset.insert_subset (Finset.mem_filter.mpr ⟨wa,e⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hx,rfl⟩)))
    have := Finset.card_le_card sub
    rw [Finset.card_triple_eq_three_iff.mpr ⟨zw,zx,wx⟩] at this
    exact this
  have size : A.card ≤ r+1 := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card from (by
      change r < A.card at high; omega))
    obtain ⟨a,m⟩ := adj_in.mp hx
    have := ho _ hv _ m a
    have := min_deg h no m
    change degIn G S v ≤ _
    omega
  have sum : ∑ _i ∈ A.image c, 3 ≤ ∑ i ∈ A.image c, mass A c i := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact long x hx
  rw [Finset.sum_const,smul_eq_mul] at sum
  have ct := Finset.card_eq_sum_card_fiberwise (f := c) (t := A.image c) (s := A)
    (fun _ hm => Finset.mem_image_of_mem _ hm)
  change A.card = ∑ i ∈ A.image c, mass A c i at ct
  rw [← ct] at sum
  have d : (A.image c).card + 1 = r := count_seen h no hv
  omega

lemma incoming_clique (h : Equal G S c) (no : ¬ Near G S r) (cap : Cap G S r) (hv : v ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (sx : Solo G S c x v)
    (sy : Solo G S c y v) : G.Adj x y := by
  by_contra na
  obtain ⟨w,hw,a,e,wx,wy⟩ := fold_pair h no hv hx hy ne sx sy na
  obtain ⟨z,hz,b,f,zx,zy⟩ := fold_pair h no hv hy hx (Ne.symm ne) sy sx
    (fun adj => na adj.symm)
  have inj := unique_rest h no cap hv (adj_in.mpr ⟨sx.1.symm,hx⟩)
    (adj_in.mpr ⟨a,hw⟩) (Ne.symm wx) e.symm
  exact zx (inj (Finset.mem_erase.mpr ⟨zy,adj_in.mpr ⟨b,hz⟩⟩)
    (Finset.mem_erase.mpr ⟨Ne.symm ne,adj_in.mpr ⟨sy.1.symm,hy⟩⟩) f)

end
end
end KKOre.Full
