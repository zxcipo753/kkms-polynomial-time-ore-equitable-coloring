module

public import KKMS.FixedHelpers
public import KKMS.FixedCounting

@[expose] public section

/-! Section 9.7 (`sec:descent`): Integer descent for `b ≥ 3` and `a ≥ b + 2` (`lem:descent`).
Using `HelperEnv` (`FixedHelpers`), `cleanStartChain` (`FixedChainLoop`), `localTestOnTerminal`
(`FixedLocalTest`), and `FixedCounting.strict_descent`, proves unconditionally that `solveDescent`
returns a valid `PhaseExit` using `≤ 1` recursive oracle call. -/

namespace KKMS.FixedDescent

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance
  FixedChains FixedChainLoop FixedLocalEngine FixedLocalTest FixedHelpers FixedCounting

variable {n r s b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-! ### 1. Elementary convex potential identities -/

private def phi (b m : ℕ) : ℕ := (m - b - 1) * (m - b - 2) / 2

private lemma two_dvd_mul_pred (k : ℕ) : 2 ∣ k * (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨(2 * t + 1) * t, by rw [ht]; ring⟩
    · exact ⟨(t + 1) * (2 * t + 1), by rw [ht]; ring⟩

private lemma phi_eq_zero {b m : ℕ} (h : m ≤ b + 1) : phi b m = 0 := by
  unfold phi; have h1 : m - b - 1 = 0 := by omega
  rw [h1]; simp

private lemma sub_le_phi (b m : ℕ) : m - b - 2 ≤ phi b m := by
  unfold phi
  by_cases h : m ≤ b + 2
  · have : m - b - 2 = 0 := by omega
    rw [this]; exact Nat.zero_le _
  · set k := m - b - 1
    have hk2 : 2 ≤ k := by omega
    have hsub : m - b - 2 = k - 1 := by omega
    rw [hsub]
    have hmul : 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) hk2
    omega

private lemma phi_mono {b m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : phi b m₁ ≤ phi b m₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

private lemma phi_succ_le (b m : ℕ) : phi b (m + 1) ≤ phi b m + (m - b - 1) := by
  unfold phi
  by_cases h : m ≤ b + 1
  · have h1 : m + 1 - b - 2 = 0 := by omega
    rw [h1]; simp
  · set k := m - b - 1
    have hk1 : 1 ≤ k := by omega
    have h1 : m + 1 - b - 1 = k + 1 := by omega
    have h2 : m + 1 - b - 2 = k := by omega
    have h3 : m - b - 2 = k - 1 := by omega
    rw [h1, h2, h3]
    have hd1 := two_dvd_mul_pred k
    have hd2 : 2 ∣ (k + 1) * k := by
      have := two_dvd_mul_pred (k + 1); simpa using this
    obtain ⟨q1, hq1⟩ := hd1
    obtain ⟨q2, hq2⟩ := hd2
    have hid : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with | zero => omega | succ t => simp; ring
    rw [hq1, hq2] at hid ⊢
    omega

private lemma phi_pred_add_le (b m : ℕ) : phi b (m - 1) + (m - b - 2) ≤ phi b m := by
  unfold phi
  by_cases h : m ≤ b + 2
  · have h1 : m - 1 - b - 2 = 0 := by omega
    have h2 : m - b - 2 = 0 := by omega
    rw [h1, h2]; simp
  · set k := m - b - 1
    have hk2 : 2 ≤ k := by omega
    have h1 : m - 1 - b - 1 = k - 1 := by omega
    have h2 : m - 1 - b - 2 = k - 2 := by omega
    have h3 : m - b - 2 = k - 1 := by omega
    rw [h1, h2, h3]
    have hd1 := two_dvd_mul_pred k
    have hd2 : 2 ∣ (k - 1) * (k - 2) := by
      have := two_dvd_mul_pred (k - 1); simpa [Nat.sub_sub] using this
    obtain ⟨q1, hq1⟩ := hd1
    obtain ⟨q2, hq2⟩ := hd2
    have hid : k * (k - 1) = (k - 1) * (k - 2) + 2 * (k - 1) := by
      rcases Nat.exists_eq_add_of_le hk2 with ⟨t, ht⟩; rw [ht]; simp; ring
    rw [hq1, hq2] at hid ⊢
    omega

/-! ### 2. Backwards reconstruction from final exchange (`hist_unique_of_final`) -/

private lemma special_clique_vs_biclique {D0 Q1 Q2 : Finset (Fin n)} {p u : Fin n}
    (hb : 3 ≤ b) (hQ1 : IsSpecialComp G Q1 Q1 b) (hQ2 : IsSpecialComp G Q2 Q2 b)
    (hp1 : p ∈ Q1) (hu1 : u ∈ Q1) (hp2 : p ∈ Q2) (hu2 : u ∈ Q2) (hpu : G.Adj p u)
    (hNeq : nbrsIn G (Q1.erase p) u = nbrsIn G (Q2.erase p) u)
    (hbi1 : IsBicliqueComp G Q1 Q1 b → ∀ y ∈ nbrsIn G (Q1.erase p) u, nbrsIn G D0 y = nbrsIn G Q1 p)
    (hbi2 : IsBicliqueComp G Q2 Q2 b → ∀ y ∈ nbrsIn G (Q2.erase p) u, nbrsIn G D0 y = nbrsIn G Q2 p) :
    nbrsIn G Q1 p = nbrsIn G Q2 p := by
  have hcl_nbrs : ∀ Q, IsCliqueComp G Q Q b → p ∈ Q → u ∈ Q →
      nbrsIn G Q p = insert u (nbrsIn G (Q.erase p) u) ∧
      (nbrsIn G (Q.erase p) u).card = b - 1 ∧
      IsCliqueIn G (nbrsIn G (Q.erase p) u) := by
    intro Q ⟨_, hQc, hQcl⟩ hpQ huQ
    have hpu_ne : u ≠ p := (G.ne_of_adj hpu).symm
    have heq1 : nbrsIn G (Q.erase p) u = (Q.erase p).erase u := by
      ext z; simp only [mem_nbrsIn, mem_erase]
      constructor
      · rintro ⟨⟨hzp, hzQ⟩, huz⟩; exact ⟨(G.ne_of_adj huz).symm, hzp, hzQ⟩
      · rintro ⟨hzu, hzp, hzQ⟩; exact ⟨⟨hzp, hzQ⟩, hQcl u huQ z hzQ hzu.symm⟩
    have heq2 : nbrsIn G Q p = Q.erase p := by
      ext z; simp only [mem_nbrsIn, mem_erase]
      constructor
      · rintro ⟨hzQ, hpz⟩; exact ⟨(G.ne_of_adj hpz).symm, hzQ⟩
      · rintro ⟨hzp, hzQ⟩; exact ⟨hzQ, hQcl p hpQ z hzQ hzp.symm⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [heq1, heq2, insert_erase (mem_erase.mpr ⟨hpu_ne, huQ⟩)]
    · rw [heq1, card_erase_of_mem (mem_erase.mpr ⟨hpu_ne, huQ⟩), card_erase_of_mem hpQ, hQc]; omega
    · rw [heq1]; intro x hx y hy hxy
      exact hQcl x (mem_of_mem_erase (mem_of_mem_erase hx)) y (mem_of_mem_erase (mem_of_mem_erase hy)) hxy
  have hbi_nbrs : ∀ Q, IsBicliqueComp G Q Q b → p ∈ Q → u ∈ Q →
      (nbrsIn G (Q.erase p) u).card = b - 1 ∧
      IsIndep G (nbrsIn G (Q.erase p) u) := by
    intro Q ⟨_, A, B, hAB, hU, hAc, hBc, hAi, hBi, hall⟩ hpQ huQ
    have haux : ∀ S1 S2 : Finset (Fin n), Disjoint S1 S2 → S1 ∪ S2 = Q → S1.card = b →
        IsIndep G S1 → IsIndep G S2 → (∀ a ∈ S1, ∀ w ∈ S2, G.Adj a w) → p ∈ S1 →
        (nbrsIn G (Q.erase p) u).card = b - 1 ∧ IsIndep G (nbrsIn G (Q.erase p) u) := by
      intro S1 S2 _ hU' h1c h1i h2i hall' hp1
      have hu2 : u ∈ S2 := (mem_union.mp (hU'.symm ▸ huQ)).resolve_left fun hu1 => h1i p hp1 u hu1 hpu
      have heq : nbrsIn G (Q.erase p) u = S1.erase p := by
        ext z; simp only [mem_nbrsIn, mem_erase]
        constructor
        · rintro ⟨⟨hzp, hzQ⟩, huz⟩
          exact ⟨hzp, (mem_union.mp (hU'.symm ▸ hzQ)).resolve_right fun hz2 => h2i u hu2 z hz2 huz⟩
        · rintro ⟨hzp, hz1⟩
          exact ⟨⟨hzp, hU' ▸ mem_union_left _ hz1⟩, (hall' z hz1 u hu2).symm⟩
      rw [heq, card_erase_of_mem hp1, h1c]
      exact ⟨rfl, fun x hx y hy => h1i x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
    rcases mem_union.mp (hU.symm ▸ hpQ) with hpA | hpB
    · exact haux A B hAB hU hAc hAi hBi hall hpA
    · exact haux B A hAB.symm (by rw [union_comm, hU]) hBc hBi hAi (fun a ha w hw => (hall w hw a ha).symm) hpB
  rcases hQ1 with hc1 | hb1 <;> rcases hQ2 with hc2 | hb2
  · rw [(hcl_nbrs Q1 hc1 hp1 hu1).1, (hcl_nbrs Q2 hc2 hp2 hu2).1, hNeq]
  · exfalso
    obtain ⟨_, hcard, hcl⟩ := hcl_nbrs Q1 hc1 hp1 hu1
    obtain ⟨_, hind⟩ := hbi_nbrs Q2 hb2 hp2 hu2
    rw [← hNeq] at hind
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (nbrsIn G (Q1.erase p) u).card by omega)
    exact hind x hx y hy (hcl x hx y hy hxy)
  · exfalso
    obtain ⟨_, hcard, hcl⟩ := hcl_nbrs Q2 hc2 hp2 hu2
    obtain ⟨_, hind⟩ := hbi_nbrs Q1 hb1 hp1 hu1
    rw [hNeq] at hind
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (nbrsIn G (Q2.erase p) u).card by omega)
    exact hind x hx y hy (hcl x hx y hy hxy)
  · obtain ⟨hcard, _⟩ := hbi_nbrs Q1 hb1 hp1 hu1
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (nbrsIn G (Q1.erase p) u).card by omega)
    rw [← hbi1 hb1 y hy, hbi2 hb2 y (hNeq ▸ hy)]

/-- **Backwards reconstruction (Section 9.7)**: two non-empty chain histories with the same final
`(dep, ins)` must have the exact same `(dep, ins)` sequence all the way back to the start. -/
theorem hist_unique_of_final {D0 H0 U0 : Finset (Fin n)} {c0 : Fin n → Fin r}
    {A : Finset (Fin r)} {H X : Fin r}
    (hb : 3 ≤ b) (hX : X ∈ A.erase H)
    {h1 h2 : List (ChainRec n)}
    (hne1 : h1 ≠ []) (hne2 : h2 ≠ [])
    (hok1 : HistAdjOk G D0 H0 U0 c0 A H b h1)
    (hok2 : HistAdjOk G D0 H0 U0 c0 A H b h2)
    (hstart1 : ∀ v, h1.getLast?.map ChainRec.dep = some v → 2 ≤ degIn G (colorClassOn U0 c0 X) v)
    (hstart2 : ∀ v, h2.getLast?.map ChainRec.dep = some v → 2 ≤ degIn G (colorClassOn U0 c0 X) v)
    (hhead : ∀ r1 r2, h1.head? = some r1 → h2.head? = some r2 → r1.dep = r2.dep ∧ r1.ins = r2.ins) :
    h1.map (fun rec => (rec.dep, rec.ins)) = h2.map (fun rec => (rec.dep, rec.ins)) := by
  induction h1 generalizing h2 with
  | nil => exact (hne1 rfl).elim
  | cons r1 tl1 ih =>
    cases h2 with
    | nil => exact (hne2 rfl).elim
    | cons r2 tl2 =>
      obtain ⟨hdep, hins⟩ := hhead r1 r2 rfl rfl
      cases tl1 with
      | nil =>
        cases tl2 with
        | nil => simp [hdep, hins]
        | cons r2' tl2' =>
          have h2le : 2 ≤ degIn G (colorClassOn U0 c0 X) r1.dep := hstart1 r1.dep rfl
          have h1eq : degIn G (colorClassOn U0 c0 X) r2.dep = 1 := hok2.1.2.2.2.2.2.1 X hX
          rw [hdep] at h2le; omega
      | cons r1' tl1' =>
        cases tl2 with
        | nil =>
          have h2le : 2 ≤ degIn G (colorClassOn U0 c0 X) r2.dep := hstart2 r2.dep rfl
          have h1eq : degIn G (colorClassOn U0 c0 X) r1.dep = 1 := hok1.1.2.2.2.2.2.1 X hX
          rw [← hdep] at h2le; omega
        | cons r2' tl2' =>
          obtain ⟨hp1Q1, hu1Q1, hpu1, _, hsp1, _, _, hH1, hDu1, hDp1, hbi1, hp1ne, hd1notQ1⟩ := hok1.1
          obtain ⟨hp2Q2, hu2Q2, hpu2, _, hsp2, _, _, hH2, hDu2, hDp2, hbi2, hp2ne, hd2notQ2⟩ := hok2.1
          have hpins : r1'.ins = r2'.ins := by
            have heq : ({r1'.ins, r1.ins} : Finset (Fin n)) = {r2'.ins, r2.ins} := by
              rw [← hH1, hdep, hH2]
            have hmem : r1'.ins ∈ ({r2'.ins, r2.ins} : Finset (Fin n)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp hmem with h | h
            · exact h
            · exact (hp1ne ((mem_singleton.mp h).trans hins.symm)).elim
          have hNeq : nbrsIn G (r1.comp.erase r1'.ins) r1.dep = nbrsIn G (r2.comp.erase r1'.ins) r1.dep := by
            rw [← hDu1, hdep, hpins, hDu2]
          have hQnbr : nbrsIn G r1.comp r1'.ins = nbrsIn G r2.comp r1'.ins :=
            special_clique_vs_biclique G (D0 := D0) hb hsp1 hsp2 hp1Q1 hu1Q1
              (hpins ▸ hp2Q2) (hdep ▸ hu2Q2) hpu1 hNeq
              (fun hbi y hy => hbi1 hbi y (hDu1.symm ▸ hy))
              (fun hbi y hy => by
                have hy' : y ∈ nbrsIn G D0 r2.dep := by rw [hDu2, ← hpins, ← hdep]; exact hy
                simpa [hpins] using hbi2 hbi y hy')
          have hdp : r1'.dep = r2'.dep := by
            have heq : insert r1'.dep (nbrsIn G r1.comp r1'.ins) = insert r2'.dep (nbrsIn G r1.comp r1'.ins) := by
              rw [← hDp1, hpins, hDp2, ← hpins, hQnbr]
            have hnot1 : r1'.dep ∉ nbrsIn G r1.comp r1'.ins := fun h => hd1notQ1 ((mem_nbrsIn G).mp h).1
            have hnot2 : r2'.dep ∉ nbrsIn G r1.comp r1'.ins := fun h => by
              rw [hQnbr] at h; exact hd2notQ2 ((mem_nbrsIn G).mp h).1
            have hmem : r1'.dep ∈ insert r2'.dep (nbrsIn G r1.comp r1'.ins) := heq ▸ mem_insert_self _ _
            exact (mem_insert.mp hmem).resolve_right hnot1
          have htl := ih (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hok1.2 hok2.2
            (fun v hv => hstart1 v hv) (fun v hv => hstart2 v hv)
            (fun a b ha hb' => by
              cases ha; cases hb'; exact ⟨hdp, hpins⟩)
          simp only [List.map_cons, hdep, hins, htl]

/-! ### 3. Chain-failure weight inequality (`weight_of_chain_fail`) -/

private lemma intermediate_deg_X_eq_one {D0 H0 U0 : Finset (Fin n)} {c0 : Fin n → Fin r}
    {A : Finset (Fin r)} {H X : Fin r} (hX : X ∈ A.erase H)
    {rec0 : ChainRec n} {tl : List (ChainRec n)}
    (hok : HistAdjOk G D0 H0 U0 c0 A H b (rec0 :: tl)) :
    ∀ rec ∈ tl, degIn G (colorClassOn U0 c0 X) rec.ins = 1 := by
  induction tl generalizing rec0 with
  | nil => intro _ h; cases h
  | cons r1 tl' ih =>
    intro rec hrec
    rcases List.mem_cons.mp hrec with rfl | htl
    · exact hok.1.2.2.2.2.2.2.1 X hX
    · exact ih hok.2 rec htl

private lemma nonlast_dep_deg_X_eq_one {D0 H0 U0 : Finset (Fin n)} {c0 : Fin n → Fin r}
    {A : Finset (Fin r)} {H X : Fin r} (hX : X ∈ A.erase H)
    {hist : List (ChainRec n)} (hok : HistAdjOk G D0 H0 U0 c0 A H b hist)
    {v0 : Fin n} (hlast : hist.getLast?.map ChainRec.dep = some v0) :
    ∀ rec ∈ hist, rec.dep ≠ v0 → degIn G (colorClassOn U0 c0 X) rec.dep = 1 := by
  induction hist with
  | nil => intro _ h; cases h
  | cons r1 tl ih =>
    cases tl with
    | nil =>
      intro rec hrec hne
      rcases List.mem_cons.mp hrec with rfl | h
      · simp at hlast; exact (hne hlast).elim
      · cases h
    | cons r2 tl' =>
      intro rec hrec hne
      rcases List.mem_cons.mp hrec with rfl | htl
      · exact hok.1.2.2.2.2.2.1 X hX
      · exact ih hok.2 hlast rec htl hne

/-- If a completed clean-start chain from `v0` ending at `z = rec0.ins` does NOT exit on any
final solo at `X` and does NOT strictly decrease `potential X0 (degIn G D) b`, then
`lam v0 ≤ mu z` and `2 ≤ degIn G X0 z`. -/
private lemma weight_of_chain_fail {V D0 D' : Finset (Fin n)} {A : Finset (Fin r)}
    {S H X : Fin r} {c0 c' : Fin n → Fin r} {v0 : Fin n} {rec0 : ChainRec n} {tl : List (ChainRec n)}
    (st' : PhaseState G V A S b s c' D') (hX : X ∈ A.erase H)
    (hXA : X ∈ A) (hv0D0 : v0 ∈ D0)
    (hXeq : colorClassOn (V \ D') c' X = colorClassOn (V \ D0) c0 X)
    (hDepsSub : ((rec0 :: tl).map ChainRec.dep).toFinset ⊆ D0)
    (hInssSub : ((rec0 :: tl).map ChainRec.ins).toFinset ⊆ colorClassOn (V \ D0) c0 H)
    (hDeq : D' = (D0 \ ((rec0 :: tl).map ChainRec.dep).toFinset) ∪ ((rec0 :: tl).map ChainRec.ins).toFinset)
    (hLast : (rec0 :: tl).getLast?.map ChainRec.dep = some v0)
    (hHistOk : HistAdjOk G D0 (colorClassOn (V \ D0) c0 H) (V \ D0) c0 A H b (rec0 :: tl))
    (hzD' : rec0.ins ∈ D')
    (hFinalSolo : ∀ w ∈ D', ∀ x ∈ colorClassOn (V \ D0) c0 X,
      nbrsIn G (colorClassOn (V \ D0) c0 X) w = {x} → degIn G D' x ≤ b + 1)
    (hLamPos : 0 < ∑ x ∈ nbrsIn G (colorClassOn (V \ D0) c0 X) v0, (degIn G D0 x - b - 2))
    (hNoDrop : potential (colorClassOn (V \ D0) c0 X) (degIn G D0) b ≤
      potential (colorClassOn (V \ D0) c0 X) (degIn G D') b) :
    (∑ x ∈ nbrsIn G (colorClassOn (V \ D0) c0 X) v0, (degIn G D0 x - b - 2)) ≤
      (∑ x ∈ nbrsIn G (colorClassOn (V \ D0) c0 X) rec0.ins, (degIn G D0 x - b - 1)) ∧
    2 ≤ degIn G (colorClassOn (V \ D0) c0 X) rec0.ins := by
  set U0 := V \ D0
  set X0 := colorClassOn U0 c0 X
  set Deps := ((rec0 :: tl).map ChainRec.dep).toFinset
  set Inss := ((rec0 :: tl).map ChainRec.ins).toFinset
  set z := rec0.ins
  have hDisjDH : Disjoint D0 (colorClassOn U0 c0 H) :=
    Finset.disjoint_left.mpr fun w hwD hwH => (mem_sdiff.mp (mem_filter.mp hwH).1).2 hwD
  have hDisjDI : Disjoint (D0 \ Deps) Inss :=
    Disjoint.mono sdiff_subset hInssSub hDisjDH
  have hv0Deps : v0 ∈ Deps := by
    have hmem : ∃ rec ∈ (rec0 :: tl), rec.dep = v0 := by
      cases hgl : (rec0 :: tl).getLast? with
      | none => simp [hgl] at hLast
      | some rl =>
        simp [hgl] at hLast
        exact ⟨rl, List.mem_of_getLast? hgl, hLast⟩
    obtain ⟨rec, hrec, rfl⟩ := hmem
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨rec, hrec, rfl⟩)
  have hInterDeg : ∀ w ∈ Inss.erase z, degIn G X0 w = 1 := fun w hw => by
    obtain ⟨hwz, hwInss⟩ := mem_erase.mp hw
    obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hwInss)
    rcases List.mem_cons.mp hrec with rfl | htl
    · exact (hwz rfl).elim
    · exact intermediate_deg_X_eq_one G hX hHistOk rec htl
  have hPointwise : ∀ x ∈ X0,
      phi b (degIn G D' x) + (if G.Adj v0 x then degIn G D0 x - b - 2 else 0) ≤
      phi b (degIn G D0 x) + (if G.Adj z x ∧ 2 ≤ degIn G X0 z then degIn G D0 x - b - 1 else 0) := by
    intro x hx
    -- Case 1: `x` is adjacent to some vertex `w ∈ Inss` with `degIn G X0 w = 1`
    by_cases hSoloHit : ∃ w ∈ Inss, G.Adj x w ∧ degIn G X0 w = 1
    · obtain ⟨w, hwInss, hxw, hwdeg1⟩ := hSoloHit
      have hwD' : w ∈ D' := hDeq ▸ mem_union_right _ hwInss
      have hnbr : nbrsIn G X0 w = {x} := by
        have hxIn : x ∈ nbrsIn G X0 w := (mem_nbrsIn G).mpr ⟨hx, hxw.symm⟩
        exact eq_singleton_iff_unique_mem.mpr ⟨hxIn, fun y hy => by
          by_contra hyx
          have hpair := card_le_card (insert_subset hy (singleton_subset_iff.mpr hxIn))
          rw [card_pair hyx] at hpair
          unfold degIn at hwdeg1; omega⟩
      have hd'le : degIn G D' x ≤ b + 1 := hFinalSolo w hwD' x hx hnbr
      rw [phi_eq_zero hd'le, zero_add]
      by_cases hvx : G.Adj v0 x
      · rw [ite_eq_left hvx]
        exact (sub_le_phi b (degIn G D0 x)).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right hvx]; exact Nat.zero_le _
    · -- Case 2: NO vertex in `Inss` adjacent to `x` has `degIn G X0 w = 1`!
      push Not at hSoloHit
      have hDegD' : degIn G D' x = degIn G (D0 \ Deps) x + degIn G Inss x := by
        unfold degIn nbrsIn
        rw [hDeq, filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hDisjDI)]
      have hInssNbrSub : nbrsIn G Inss x ⊆ if G.Adj z x ∧ 2 ≤ degIn G X0 z then {z} else ∅ := by
        intro w hw
        obtain ⟨hwInss, hxw⟩ := (mem_nbrsIn G).mp hw
        by_cases hwz : w = z
        · subst w
          have hzdeg : degIn G X0 z ≠ 1 := fun h1 => hSoloHit z hwInss hxw h1
          have hzpos : 1 ≤ degIn G X0 z := by
            obtain ⟨y, hy, hzy⟩ := st'.contacts z hzD' X hXA
            exact card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨hXeq ▸ hy, hzy⟩⟩
          have hz2 : 2 ≤ degIn G X0 z := by omega
          rw [ite_eq_left ⟨hxw.symm, hz2⟩]; exact mem_singleton_self z
        · exact (hSoloHit w hwInss hxw (hInterDeg w (mem_erase.mpr ⟨hwz, hwInss⟩))).elim
      have hInssDegLe : degIn G Inss x ≤ if G.Adj z x ∧ 2 ≤ degIn G X0 z then 1 else 0 := by
        have h1 := card_le_card hInssNbrSub
        by_cases hcond : G.Adj z x ∧ 2 ≤ degIn G X0 z
        · rw [ite_eq_left hcond] at h1 ⊢; simpa [degIn] using h1
        · rw [ite_eq_right hcond] at h1 ⊢; simpa [degIn] using h1
      have hRestLe : degIn G (D0 \ Deps) x ≤ degIn G D0 x - if G.Adj v0 x then 1 else 0 := by
        by_cases hvx : G.Adj v0 x
        · rw [ite_eq_left hvx]
          have hsub : nbrsIn G (D0 \ Deps) x ⊆ (nbrsIn G D0 x).erase v0 := by
            intro w hw; obtain ⟨hwS, hxw⟩ := (mem_nbrsIn G).mp hw
            exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hwS).2 (e ▸ hv0Deps),
              (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hwS).1, hxw⟩⟩
          have hv0In : v0 ∈ nbrsIn G D0 x := (mem_nbrsIn G).mpr ⟨hv0D0, hvx.symm⟩
          have h1 := card_le_card hsub
          rw [card_erase_of_mem hv0In] at h1; exact h1
        · rw [ite_eq_right hvx, Nat.sub_zero]; exact degIn_mono G sdiff_subset x
      by_cases hvx : G.Adj v0 x <;> by_cases hcond : G.Adj z x ∧ 2 ≤ degIn G X0 z
      · rw [ite_eq_left hvx] at hRestLe ⊢; rw [ite_eq_left hcond] at hInssDegLe ⊢
        have hv0pos : 1 ≤ degIn G D0 x := card_pos.mpr ⟨v0, (mem_nbrsIn G).mpr ⟨hv0D0, hvx.symm⟩⟩
        have hd'le : degIn G D' x ≤ degIn G D0 x := by omega
        exact Nat.add_le_add (phi_mono hd'le) (by omega)
      · rw [ite_eq_left hvx] at hRestLe ⊢; rw [ite_eq_right hcond] at hInssDegLe ⊢
        have hd'le : degIn G D' x ≤ degIn G D0 x - 1 := by omega
        rw [add_zero]
        exact (Nat.add_le_add_right (phi_mono hd'le) _).trans (phi_pred_add_le b (degIn G D0 x))
      · rw [ite_eq_right hvx] at hRestLe ⊢; rw [ite_eq_left hcond] at hInssDegLe ⊢
        have hd'le : degIn G D' x ≤ degIn G D0 x + 1 := by omega
        rw [add_zero]
        exact (phi_mono hd'le).trans (phi_succ_le b (degIn G D0 x))
      · rw [ite_eq_right hvx] at hRestLe ⊢; rw [ite_eq_right hcond] at hInssDegLe ⊢
        have hd'le : degIn G D' x ≤ degIn G D0 x := by omega
        rw [add_zero, add_zero]; exact phi_mono hd'le
  have hsum := sum_le_sum hPointwise
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hpot0 : ∑ x ∈ X0, phi b (degIn G D0 x) = potential X0 (degIn G D0) b := rfl
  have hpot' : ∑ x ∈ X0, phi b (degIn G D' x) = potential X0 (degIn G D') b := rfl
  have hlamEq : ∑ x ∈ X0, (if G.Adj v0 x then degIn G D0 x - b - 2 else 0) =
      ∑ x ∈ nbrsIn G X0 v0, (degIn G D0 x - b - 2) := by
    rw [← sum_filter]; rfl
  have hmuEq : ∑ x ∈ X0, (if G.Adj z x ∧ 2 ≤ degIn G X0 z then degIn G D0 x - b - 1 else 0) =
      if 2 ≤ degIn G X0 z then ∑ x ∈ nbrsIn G X0 z, (degIn G D0 x - b - 1) else 0 := by
    by_cases hz2 : 2 ≤ degIn G X0 z
    · rw [ite_eq_left hz2, ← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext x; simp [mem_nbrsIn, hz2]
    · rw [ite_eq_right hz2]; simp [hz2]
  rw [hpot0, hpot', hlamEq, hmuEq] at hsum
  by_cases hz2 : 2 ≤ degIn G X0 z
  · rw [ite_eq_left hz2] at hsum
    exact ⟨by omega, hz2⟩
  · rw [ite_eq_right hz2, add_zero] at hsum
    omega

/-! ### 4. Helper lemmas for single descent iteration (`descentStep`) -/

omit [DecidableRel G.Adj] in
private lemma singleton_hist_ins_eq {V D0 D' : Finset (Fin n)} {A : Finset (Fin r)}
    {S H : Fin r} {c0 c' : Fin n → Fin r} {v0 p0 : Fin n} {r0 : ChainRec n}
    (st' : PhaseState G V A S b s c' D') (hp0H0 : p0 ∈ colorClassOn (V \ D0) c0 H)
    (hv0p0 : G.Adj v0 p0)
    (hHeq : colorClassOn (V \ D') c' H =
      (colorClassOn (V \ D0) c0 H \ ([r0].map ChainRec.ins).toFinset) ∪ ([r0].map ChainRec.dep).toFinset)
    (hLast : ([r0]).getLast?.map ChainRec.dep = some v0) :
    r0.dep = v0 ∧ r0.ins = p0 := by
  simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hLast
  refine ⟨hLast, ?_⟩
  by_contra hne
  have hv0H' : v0 ∈ colorClassOn (V \ D') c' H := by
    rw [hHeq]; apply mem_union_right; simp [hLast]
  have hp0H' : p0 ∈ colorClassOn (V \ D') c' H := by
    rw [hHeq]; apply mem_union_left
    exact mem_sdiff.mpr ⟨hp0H0, by simp [Ne.symm hne]⟩
  exact st'.proper v0 (mem_filter.mp hv0H').1 p0 (mem_filter.mp hp0H').1 hv0p0
    ((mem_filter.mp hv0H').2.trans (mem_filter.mp hp0H').2.symm)

private lemma deg_in_D_of_two_X {V D0 : Finset (Fin n)} {A : Finset (Fin r)} {S H X : Fin r}
    {c0 : Fin n → Fin r} {z : Fin n}
    (st0 : PhaseState G V A S b s c0 D0) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hH : H ∈ A) (hX : X ∈ A.erase H)
    (hzH : z ∈ colorClassOn (V \ D0) c0 H) (hzImmov : z ∉ movable G (V \ D0) c0 A H)
    (hzX2 : 2 ≤ degIn G (colorClassOn (V \ D0) c0 X) z) :
    degIn G D0 z ≤ b := by
  set U0 := V \ D0
  have hzU : z ∈ U0 := (mem_filter.mp hzH).1
  have hfib : degIn G U0 z = ∑ k ∈ A, degIn G (colorClassOn U0 c0 k) z := by
    unfold degIn
    have heq : nbrsIn G U0 z = (nbrsIn G U0 z).filter (fun w => c0 w ∈ A) := by
      ext w; simp only [mem_filter, mem_nbrsIn]
      exact ⟨fun h => ⟨h, st0.colA w h.1⟩, fun h => h.1⟩
    rw [heq, ← sum_card_fiberwise_eq_card_filter (nbrsIn G U0 z) A c0]
    refine sum_congr rfl fun k _ => ?_
    congr 1; ext w; simp [colorClassOn, mem_nbrsIn]; tauto
  have hhit : ∀ k ∈ A.erase H, 1 ≤ degIn G (colorClassOn U0 c0 k) z := fun k hk => by
    by_contra h0
    have hmiss : ∀ w ∈ colorClassOn U0 c0 k, ¬ G.Adj z w := fun w hw hzw => by
      have : 1 ≤ degIn G (colorClassOn U0 c0 k) z := card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, hzw⟩⟩
      omega
    exact hzImmov (mem_filter.mpr ⟨hzH, k, (mem_erase.mp hk).2, (mem_erase.mp hk).1, hmiss⟩)
  have hsumA : A.card ≤ degIn G U0 z := by
    rw [hfib, ← add_sum_erase A _ hH, ← add_sum_erase (A.erase H) _ hX]
    have hrest : ((A.erase H).erase X).card ≤ ∑ k ∈ (A.erase H).erase X, degIn G (colorClassOn U0 c0 k) z := by
      calc ((A.erase H).erase X).card = ∑ _k ∈ (A.erase H).erase X, 1 := by simp
        _ ≤ _ := sum_le_sum fun k hk => hhit k (mem_of_mem_erase hk)
    rw [card_erase_of_mem hX, card_erase_of_mem hH] at hrest
    have hA2 : 2 ≤ A.card := by
      have := card_le_card (insert_subset (mem_of_mem_erase hX) (singleton_subset_iff.mpr hH))
      rw [card_pair (mem_erase.mp hX).1] at this; exact this
    omega
  have hsp : degIn G U0 z + degIn G D0 z = degIn G V z := degIn_sdiff G st0.sub z
  have hdv := hd z (sdiff_subset hzU)
  have hAb := st0.hAb
  omega

private lemma solo_helpers_lower_bound {V D0 : Finset (Fin n)} {A Hs : Finset (Fin r)} {S X : Fin r}
    {c0 : Fin n → Fin r} {v : Fin n}
    (st0 : PhaseState G V A S b s c0 D0) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hX : X ∈ A.erase S) (hHs : Hs ⊆ A.erase S) (hXnotHs : X ∉ Hs)
    (hvD0 : v ∈ D0) (hvX2 : 2 ≤ degIn G (colorClassOn (V \ D0) c0 X) v) :
    degIn G D0 v + Hs.card + 1 ≤ b + (Hs.filter fun H => degIn G (colorClassOn (V \ D0) c0 H) v = 1).card := by
  set U0 := V \ D0
  set SoloH := Hs.filter fun H => degIn G (colorClassOn U0 c0 H) v = 1
  have hfib : degIn G U0 v = ∑ k ∈ A, degIn G (colorClassOn U0 c0 k) v := by
    unfold degIn
    have heq : nbrsIn G U0 v = (nbrsIn G U0 v).filter (fun w => c0 w ∈ A) := by
      ext w; simp only [mem_filter, mem_nbrsIn]
      exact ⟨fun h => ⟨h, st0.colA w h.1⟩, fun h => h.1⟩
    rw [heq, ← sum_card_fiberwise_eq_card_filter (nbrsIn G U0 v) A c0]
    refine sum_congr rfl fun k _ => ?_
    congr 1; ext w; simp [colorClassOn, mem_nbrsIn]; tauto
  have hXHsSub : insert X Hs ⊆ A := insert_subset (mem_of_mem_erase hX) (Subset.trans hHs (erase_subset _ _))
  have hsplitA : ∑ k ∈ A, degIn G (colorClassOn U0 c0 k) v =
      (∑ k ∈ insert X Hs, degIn G (colorClassOn U0 c0 k) v) +
      (∑ k ∈ A \ insert X Hs, degIn G (colorClassOn U0 c0 k) v) := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hXHsSub]
  have hRest : (A \ insert X Hs).card ≤ ∑ k ∈ A \ insert X Hs, degIn G (colorClassOn U0 c0 k) v := by
    calc (A \ insert X Hs).card = ∑ _k ∈ A \ insert X Hs, 1 := by simp
      _ ≤ _ := sum_le_sum fun k hk => by
          obtain ⟨w, hw, hvw⟩ := st0.contacts v hvD0 k (mem_sdiff.mp hk).1
          exact card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, hvw⟩⟩
  have hHsSum : 2 * Hs.card ≤ SoloH.card + ∑ H ∈ Hs, degIn G (colorClassOn U0 c0 H) v := by
    have hsp : ∑ H ∈ Hs, degIn G (colorClassOn U0 c0 H) v =
        (∑ H ∈ SoloH, degIn G (colorClassOn U0 c0 H) v) +
        (∑ H ∈ Hs \ SoloH, degIn G (colorClassOn U0 c0 H) v) := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset _ _)]
    have h1 : SoloH.card ≤ ∑ H ∈ SoloH, degIn G (colorClassOn U0 c0 H) v := by
      calc SoloH.card = ∑ _H ∈ SoloH, 1 := by simp
        _ ≤ _ := sum_le_sum fun H hH => by rw [(mem_filter.mp hH).2]
    have h2 : 2 * (Hs \ SoloH).card ≤ ∑ H ∈ Hs \ SoloH, degIn G (colorClassOn U0 c0 H) v := by
      calc 2 * (Hs \ SoloH).card = ∑ _H ∈ Hs \ SoloH, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun H hH => by
            obtain ⟨hHmem, hHnot⟩ := mem_sdiff.mp hH
            have hne1 : degIn G (colorClassOn U0 c0 H) v ≠ 1 := fun e => hHnot (mem_filter.mpr ⟨hHmem, e⟩)
            obtain ⟨w, hw, hvw⟩ := st0.contacts v hvD0 H (mem_of_mem_erase (hHs hHmem))
            have hpos : 1 ≤ degIn G (colorClassOn U0 c0 H) v := card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, hvw⟩⟩
            omega
    have hsc : (Hs \ SoloH).card + SoloH.card = Hs.card := by
      have hsub : SoloH ⊆ Hs := filter_subset _ _
      have hle : SoloH.card ≤ Hs.card := card_le_card hsub
      rw [card_sdiff_of_subset hsub]; omega
    omega
  rw [sum_insert hXnotHs] at hsplitA
  rw [card_sdiff_of_subset hXHsSub, card_insert_of_notMem hXnotHs] at hRest
  have hcardLe : Hs.card + 1 ≤ A.card := by
    have := card_le_card hXHsSub; rw [card_insert_of_notMem hXnotHs] at this; exact this
  have hspV : degIn G U0 v + degIn G D0 v = degIn G V v := degIn_sdiff G st0.sub v
  have hdv := hd v (st0.sub hvD0)
  have hAb := st0.hAb
  omega

/-- Result of running one descent trial `(v, H, avoidFirst)` followed by `updateHelperEnv` and
testing all final solos at `X` for exits + checking strict potential decrease. -/
private structure TrialFailure (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V D0 : Finset (Fin n)) (A : Finset (Fin r)) (S H X : Fin r) (b : ℕ) (c0 : Fin n → Fin r)
    (v : Fin n) (avoidFirst : Option (Fin n)) : Type where
  c' : Fin n → Fin r
  D' : Finset (Fin n)
  rec0 : ChainRec n
  tl : List (ChainRec n)
  st' : PhaseState G V A S b s c' D'
  hClean' : IsClean G D' b
  hDepsSub : ((rec0 :: tl).map ChainRec.dep).toFinset ⊆ D0
  hInssSub : ((rec0 :: tl).map ChainRec.ins).toFinset ⊆ colorClassOn (V \ D0) c0 H
  hDeq : D' = (D0 \ ((rec0 :: tl).map ChainRec.dep).toFinset) ∪ ((rec0 :: tl).map ChainRec.ins).toFinset
  hHeq : colorClassOn (V \ D') c' H =
    (colorClassOn (V \ D0) c0 H \ ((rec0 :: tl).map ChainRec.ins).toFinset) ∪ ((rec0 :: tl).map ChainRec.dep).toFinset
  hLast : (rec0 :: tl).getLast?.map ChainRec.dep = some v
  hHistOk : HistAdjOk G D0 (colorClassOn (V \ D0) c0 H) (V \ D0) c0 A H b (rec0 :: tl)
  hImmov : ∀ rec ∈ rec0 :: tl, rec.ins ∉ movable G (V \ D0) c0 A H
  hzD' : rec0.ins ∈ D'
  hnowF : ∀ w ∈ D' ∩ D0, nbrsIn G (colorClassOn (V \ D0) c0 H) w = {rec0.ins} →
    (∀ d ∈ (tl.map ChainRec.dep).toFinset, ¬ G.Adj w d) → G.Adj rec0.dep w
  hAvoidOk : ∀ a, avoidFirst = some a → ∀ (h2 : 2 ≤ (rec0 :: tl).length),
    ((rec0 :: tl)[(rec0 :: tl).length - 2]'(by omega)).dep ≠ a
  hLamLe : (∑ x ∈ nbrsIn G (colorClassOn (V \ D0) c0 X) v, (degIn G D0 x - b - 2)) ≤
    (∑ x ∈ nbrsIn G (colorClassOn (V \ D0) c0 X) rec0.ins, (degIn G D0 x - b - 1))
  hzX2 : 2 ≤ degIn G (colorClassOn (V \ D0) c0 X) rec0.ins

/-- Computable outcome of one descent trial (`runOneTrial_fn`). -/
inductive TrialRes (n r : ℕ) where
  | exit (ex : PhaseExit n r) (ot : Option FixedSchedule.CallTree)
  | drop (hs' : HelperState n r)
  | fail (c' : Fin n → Fin r) (D' : Finset (Fin n)) (hist : List (ChainRec n))

/-- Computable single descent trial `(v, H, avoidFirst)` on pure-data `HelperState`. -/
def runOneTrial_fn (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (hs : HelperState n r) (hb : 3 ≤ b) (oracle : DivOracle n b)
    (H : Fin r) (v p0 : Fin n) (avoidFirst : Option (Fin n)) : TrialRes n r :=
  let D0 := hs.D
  let U0 := V \ D0
  let c0 := hs.c
  let X := hs.X
  let X0 := colorClassOn U0 c0 X
  let tH := hs.treeOf H
  match cleanStartChain G (s := s) oracle V D0 A hB hs.S H tH c0 v p0 avoidFirst with
  | ChainRes.exit ex ot => TrialRes.exit ex ot
  | ChainRes.done c' D' hist' =>
    match updateHelperEnv_fn G (s := s) V A hB hs H c' D' (by omega) (fun _ => oracle) with
    | Sum.inl (ex, ot) => TrialRes.exit ex ot
    | Sum.inr hs' =>
      let tX' := hs'.treeOf hs'.X
      match CompUtil.findFin2 (fun w x => w ∈ D' ∧ x ∈ X0 ∧ nbrsIn G X0 w = {x} ∧ b + 2 ≤ degIn G D' x) with
      | some ⟨(w, x), _⟩ =>
        match soloExchange G V D' A hB hs.S X tX' c' w x (fun () => balanceCleanDel G oracle D' s w) with
        | some (ex, ot) => TrialRes.exit ex ot
        | none => TrialRes.fail c' D' hist'
      | none =>
        if potential X0 (degIn G D') b < potential X0 (degIn G D0) b then
          TrialRes.drop hs'
        else
          TrialRes.fail c' D' hist'

set_option maxHeartbeats 1200000 in
private theorem runOneTrial_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {hs : HelperState n r} (hval : hs.Valid G V A b s) (hb : 3 ≤ b) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (oracle : DivOracle n b) {H : Fin r} {v p0 : Fin n} (avoidFirst : Option (Fin n))
    (hH : H ∈ hs.Hs) (hvD0 : v ∈ hs.D) (hvDeg : degIn G hs.D v ≤ b - 1)
    (hp0H0 : p0 ∈ colorClassOn (V \ hs.D) hs.c H)
    (hsolo0 : nbrsIn G (colorClassOn (V \ hs.D) hs.c H) v = {p0})
    (hAvoidPre : avoidFirst.isSome → degIn G hs.D v = 0)
    (hLamPos : 0 < ∑ x ∈ nbrsIn G (colorClassOn (V \ hs.D) hs.c hs.X) v, (degIn G hs.D x - b - 2)) :
    match runOneTrial_fn G (s := s) V A hB hs hb oracle H v p0 avoidFirst with
    | TrialRes.exit ex ot => ex.Valid G V A s ∧ OracleTreeOk b hs.D.card s ot
    | TrialRes.drop hs' =>
      hs'.Valid G V A b s ∧
      hs'.S = hs.S ∧ hs'.X = hs.X ∧ hs'.Hs = hs.Hs ∧ hs'.omitW = hs.omitW ∧
      colorClassOn (V \ hs'.D) hs'.c hs.X = colorClassOn (V \ hs.D) hs.c hs.X ∧
      potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G hs'.D) b <
        potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G hs.D) b
    | TrialRes.fail c' D' hist' =>
      ∃ rec0 tl, hist' = rec0 :: tl ∧
        Nonempty { tf : TrialFailure (s := s) G V hs.D A hs.S H hs.X b hs.c v avoidFirst //
          tf.c' = c' ∧ tf.D' = D' ∧ tf.rec0 = rec0 ∧ tf.tl = tl } := by
  have ⟨⟨⟨env, hS, hc, hD, hX, hHs, hOmit⟩⟩, _, hTrees⟩ := hval
  have hst : PhaseState G V A hs.S b s hs.c hs.D := by
    rw [← hS, ← hc, ← hD]; exact env.st
  have hClean0 : IsClean G hs.D b := by
    rw [← hD]; exact env.hStruct.2 hb
  have hHenv : H ∈ env.Hs := hHs.symm ▸ hH
  have hHmem : H ∈ A.erase hs.S := by rw [← hS]; exact env.hHs hHenv
  have hXmem : hs.X ∈ A.erase hs.S := by rw [← hS, ← hX]; exact env.hX
  have hXneH : hs.X ≠ H := fun e => env.hXnotHs (by rw [hX, e]; exact hHenv)
  obtain ⟨htH, hHleaf⟩ := hTrees H (mem_insert_of_mem hH)
  have hspec := cleanStartChain_spec G (s := s) (hB := hB) oracle hb hst hd hClean0 hvD0 hvDeg
    (Or.inr ⟨hHmem, htH, hHleaf⟩) hp0H0 hsolo0 hAvoidPre
  unfold runOneTrial_fn
  dsimp only
  cases hres : cleanStartChain G (s := s) oracle V hs.D A hB hs.S H (hs.treeOf H) hs.c v p0 avoidFirst with
  | exit ex ot =>
    rw [hres] at hspec; exact hspec
  | done c' D' hist' =>
    rw [hres] at hspec; dsimp only
    obtain ⟨st', hClean', _, hMov', hOther', hDepsSub, hInssSub, hDeq, hHeq,
      hLast, hHistOk, hImmov, ⟨rec0, tl, hhistEq, hzD', hnowF⟩, hAvoidOk⟩ := hspec
    have hD'eq : D'.card = hs.D.card := st'.dcard.trans hst.dcard.symm
    have hMovSub : movable G (V \ hs.D) hs.c A H ⊆ colorClassOn (V \ D') c' H :=
      fun m hm => (mem_filter.mp (hMov' m hm)).1
    have hStruct' : (b = 2 → IsBipartiteOn G D') ∧ (3 ≤ b → IsClean G D' b) :=
      ⟨fun h => by omega, fun _ => hClean'⟩
    have hupd := updateHelperEnv_fn_spec G (hB := hB) hval hd hH st' hStruct' hOther' hMovSub (fun _ => oracle)
    cases hup : updateHelperEnv_fn G (s := s) V A hB hs H c' D' (by omega) (fun _ => oracle) with
    | inl exOt =>
      rcases exOt with ⟨ex, ot⟩
      rw [hup] at hupd; dsimp only
      exact ⟨hupd.1, hD'eq ▸ hupd.2⟩
    | inr hs' =>
      rw [hup] at hupd; dsimp only
      obtain ⟨hval', hS', hc', hD', hX', hHs', hOmit'⟩ := hupd
      have hXeq : colorClassOn (V \ D') c' hs.X = colorClassOn (V \ hs.D) hs.c hs.X :=
        hOther' hs.X (mem_erase.mpr ⟨hXneH, mem_of_mem_erase hXmem⟩)
      obtain ⟨htX', hXleaf'⟩ := hval'.2.2 hs'.X (mem_insert_self _ _)
      rw [hS', hc', hD', hX'] at htX'
      rw [hS', hX'] at hXleaf'
      cases hbad : CompUtil.findFin2 (fun w x =>
          w ∈ D' ∧ x ∈ colorClassOn (V \ hs.D) hs.c hs.X ∧
          nbrsIn G (colorClassOn (V \ hs.D) hs.c hs.X) w = {x} ∧ b + 2 ≤ degIn G D' x) with
      | some wwx =>
        dsimp only
        obtain ⟨⟨w, x⟩, hwD', hxX0, hsoloW, hxDeg⟩ := wwx
        dsimp only at hwD' hxX0 hsoloW hxDeg
        have hbal := balanceCleanDel_spec G oracle hb st'.dcard (fun y hy => st'.deg_in_D G hd y hy) hClean' hwD'
        have hxX' : x ∈ colorClassOn (V \ D') c' hs.X := hXeq.symm ▸ hxX0
        have hse := soloExchange_spec G (hB := hB) (bal := fun () => balanceCleanDel G oracle D' s w)
          st' hd (Or.inr ⟨hXmem, htX', hXleaf'⟩) hwD' hxX' (hXeq.symm ▸ hsoloW) hbal
        cases hseres : soloExchange G V D' A hB hs.S hs.X (hs'.treeOf hs'.X) c' w x
            (fun () => balanceCleanDel G oracle D' s w) with
        | some ec =>
          dsimp only
          rw [hX'] at hseres
          have h1 := hse.1 ec.1 ec.2 hseres
          exact ⟨h1.1, hD'eq ▸ h1.2⟩
        | none =>
          exfalso
          rw [hX'] at hseres
          have hxImmov := (hse.2 hseres).1
          have hle := st'.immov_deg_in_D G hd (mem_of_mem_erase hXmem) hxX' hxImmov
          omega
      | none =>
        dsimp only
        have hFinalSolo : ∀ w ∈ D', ∀ x ∈ colorClassOn (V \ hs.D) hs.c hs.X,
            nbrsIn G (colorClassOn (V \ hs.D) hs.c hs.X) w = {x} → degIn G D' x ≤ b + 1 := by
          intro w hw x hx hsolo
          by_contra hgt
          exact (CompUtil.findFin2_eq_none_iff _).mp hbad w x ⟨hw, hx, hsolo, by omega⟩
        by_cases hDrop : potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G D') b <
            potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G hs.D) b
        · rw [ite_eq_left hDrop]
          exact ⟨hval', hS', hX', hHs', hOmit', by rw [hc', hD']; exact hXeq, by rw [hD']; exact hDrop⟩
        · rw [ite_eq_right hDrop]
          have hNoDrop : potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G hs.D) b ≤
              potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G D') b := Nat.not_lt.mp hDrop
          subst hhistEq
          obtain ⟨hLamLe, hzX2⟩ := weight_of_chain_fail G st'
            (mem_erase.mpr ⟨hXneH, mem_of_mem_erase hXmem⟩) (mem_of_mem_erase hXmem) hvD0
            hXeq hDepsSub hInssSub hDeq hLast hHistOk hzD' hFinalSolo hLamPos hNoDrop
          exact ⟨rec0, tl, rfl, ⟨⟨⟨c', D', rec0, tl, st', hClean', hDepsSub, hInssSub, hDeq, hHeq,
            hLast, hHistOk, hImmov, hzD', hnowF, hAvoidOk, hLamLe, hzX2⟩, rfl, rfl, rfl, rfl⟩⟩⟩

/-! ### 5. Computable single descent iteration (`descentStep_fn`, Lemma 9.7) & full solver (`solveDescent_fn`) -/

/-- Outcome of one computable descent step (`descentStep_fn`). -/
inductive DescentOut (n r : ℕ) where
  | exit (ex : PhaseExit n r) (ot : Option FixedSchedule.CallTree)
  | drop (hs' : HelperState n r)

/-- Computable Lemma 9.7 (`lem:descent`) step on a `HelperState` with `b ≥ 3`. -/
def descentStep_fn (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (hs : HelperState n r) (hb : 3 ≤ b) (oracle : DivOracle n b) : DescentOut n r :=
  let D0 := hs.D
  let U0 := V \ D0
  let c0 := hs.c
  let X := hs.X
  let X0 := colorClassOn U0 c0 X
  let Hs := hs.Hs
  match localTestOnTerminal_fn G (s := s) V D0 A hB hs.S X (hs.treeOf X) c0 (by omega) (fun _ => oracle) with
  | some (ex, ot) => DescentOut.exit ex ot
  | none =>
    let lam : Fin n → ℕ := fun v => ∑ x ∈ nbrsIn G X0 v, (degIn G D0 x - b - 2)
    let res := (D0.sort (· ≤ ·)).findSome? fun v =>
      (Hs.sort (· ≤ ·)).findSome? fun H =>
        if 0 < lam v ∧ degIn G (colorClassOn U0 c0 H) v = 1 then
          match CompUtil.findFin (fun p => p ∈ nbrsIn G (colorClassOn U0 c0 H) v) with
          | none => none
          | some ⟨p0, _⟩ =>
            match runOneTrial_fn G (s := s) V A hB hs hb oracle H v p0 none with
            | TrialRes.exit ex ot => some (DescentOut.exit ex ot)
            | TrialRes.drop hs' => some (DescentOut.drop hs')
            | TrialRes.fail _ _ hist0 =>
              if degIn G D0 v = 0 then
                let avoid := if h2 : 2 ≤ hist0.length then some (hist0[hist0.length - 2]'(by omega)).dep else none
                match runOneTrial_fn G (s := s) V A hB hs hb oracle H v p0 avoid with
                | TrialRes.exit ex ot => some (DescentOut.exit ex ot)
                | TrialRes.drop hs' => some (DescentOut.drop hs')
                | TrialRes.fail _ _ _ => none
              else none
        else none
    match res with
    | some out => out
    | none => DescentOut.exit (PhaseExit.equal c0) none

set_option maxHeartbeats 2800000 in
/-- **Lemma 9.7 (`lem:descent`) spec**: `descentStep_fn` unconditionally returns either a valid
`PhaseExit` with `OracleTreeOk`, or an updated `HelperState` with strictly smaller potential. -/
theorem descentStep_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {hs : HelperState n r} (hval : hs.Valid G V A b s) (hb : 3 ≤ b)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (oracle : DivOracle n b) :
    match descentStep_fn G (s := s) V A hB hs hb oracle with
    | DescentOut.exit ex ot => ex.Valid G V A s ∧ OracleTreeOk b hs.D.card s ot
    | DescentOut.drop hs' =>
      hs'.Valid G V A b s ∧
      hs'.S = hs.S ∧ hs'.X = hs.X ∧ hs'.Hs = hs.Hs ∧ hs'.omitW = hs.omitW ∧
      colorClassOn (V \ hs'.D) hs'.c hs.X = colorClassOn (V \ hs.D) hs.c hs.X ∧
      potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G hs'.D) b <
        potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G hs.D) b := by
  rcases hs with ⟨S0, c0', D0', X0', Hs0', omitW0', md0, tr0⟩
  obtain ⟨⟨⟨env, hS, hc, hD, hX, hHs, hOmit⟩⟩, hMd0, hTrees⟩ := hval
  dsimp only at hS hc hD hX hHs hOmit hMd0 hTrees
  subst hS hc hD hX hHs hOmit
  set hs : HelperState n r := ⟨env.S, env.c, env.D, env.X, env.Hs, env.omitW, md0, tr0⟩
  have hval : hs.Valid G V A b s := ⟨⟨⟨env, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, hMd0, hTrees⟩
  set D0 := env.D
  set U0 := V \ D0
  set c0 := env.c
  set X := env.X
  set X0 := colorClassOn U0 c0 X
  set Hs := env.Hs
  set M := movable G U0 c0 A X
  have hAS : A ≠ {env.S} := fun e => by
    have h1 : X ≠ env.S := (mem_erase.mp env.hX).1
    have h2 : X ∈ ({env.S} : Finset (Fin r)) := e ▸ (mem_erase.mp env.hX).2
    exact h1 (mem_singleton.mp h2)
  obtain ⟨htX, hXleaf⟩ := hTrees X (mem_insert_self X Hs)
  have hloc := localTestOnTerminal_fn_spec G (hB := hB) env.st hd env.hStruct
    (Or.inr ⟨env.hX, htX, hXleaf⟩) (fun _ => oracle)
  unfold descentStep_fn
  dsimp only [hs]
  cases hlt : localTestOnTerminal_fn G (s := s) V D0 A hB env.S X (tr0 X) c0 (by omega) (fun _ => oracle) with
  | some p =>
    rcases p with ⟨ex, ot⟩
    rw [hlt] at hloc; exact hloc
  | none =>
    rw [hlt] at hloc; dsimp only
    rw [ite_eq_right hAS] at hloc
    obtain ⟨hexh⟩ := hloc
    have hPress := (pressure_of_exhaust G env.st hd env.hX hexh).1
    set F := X0.filter fun x => b + 2 ≤ degIn G D0 x
    have hFsubM : F ⊆ M := fun x hx => by
      obtain ⟨hxX0, hxDeg⟩ := mem_filter.mp hx
      by_contra hnotM
      have h1 := env.st.immov_deg_in_D G hd (mem_of_mem_erase env.hX) hxX0 hnotM
      have : env.D = D0 := rfl; rw [this] at h1; omega
    have hExcess : (2 : ℤ) ≤ ∑ x ∈ F, ((degIn G D0 x : ℤ) - 2 * (b : ℤ)) := by
      have hsplit : ∑ x ∈ M, ((degIn G D0 x : ℤ) - 2 * (b : ℤ)) =
          (∑ x ∈ F, ((degIn G D0 x : ℤ) - 2 * (b : ℤ))) +
          (∑ x ∈ M \ F, ((degIn G D0 x : ℤ) - 2 * (b : ℤ))) := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hFsubM]
      have hNonpos : ∑ x ∈ M \ F, ((degIn G D0 x : ℤ) - 2 * (b : ℤ)) ≤ 0 := by
        refine sum_nonpos fun x hx => ?_
        have hxX0 : x ∈ X0 := (mem_filter.mp (mem_sdiff.mp hx).1).1
        have hltD : degIn G D0 x < b + 2 := by
          by_contra hge; exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxX0, Nat.not_lt.mp hge⟩)
        omega
      have hMtot : (2 : ℤ) ≤ ∑ x ∈ M, ((degIn G D0 x : ℤ) - 2 * (b : ℤ)) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
        have hP' : (2 * b * M.card + 2 : ℤ) ≤ ∑ x ∈ M, (degIn G D0 x : ℤ) := by
          exact_mod_cast hPress
        linarith
      linarith
    let lam : Fin n → ℕ := fun v => ∑ x ∈ nbrsIn G X0 v, (degIn G D0 x - b - 2)
    let mu : Fin n → ℕ := fun z => ∑ x ∈ nbrsIn G X0 z, (degIn G D0 x - b - 1)
    have hCharged : ∀ v ∈ D0, 0 < lam v → 2 ≤ degIn G X0 v ∧ degIn G D0 v ≤ b - 1 := fun v hvD0 hpos => by
      have hexX : ∃ x ∈ nbrsIn G X0 v, 0 < degIn G D0 x - b - 2 := by
        by_contra hno; push Not at hno
        have h0 : lam v = 0 := sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero (hno x hx)
        omega
      obtain ⟨x, hxNbr, hxBig⟩ := hexX
      obtain ⟨hxX0, hvx⟩ := (mem_nbrsIn G).mp hxNbr
      have hxF : x ∈ F := mem_filter.mpr ⟨hxX0, by omega⟩
      have hxM : x ∈ M := hFsubM hxF
      have hxCcur : x ∈ hexh.Ccur := hexh.hMsub hxM
      have hvDcur : v ∈ hexh.Dcur := by
        by_contra hnot
        exact hexh.hDelNoC v (mem_sdiff.mpr ⟨hvD0, hnot⟩) x hxCcur hvx
      have hvxCur : hexh.Gcur.Adj v x := (hexh.hAdjC v hvDcur x hxCcur).mpr hvx
      have hex2 : ∃ c' ∈ hexh.Ccur.erase x, hexh.Gcur.Adj v c' := by
        by_contra hno; push Not at hno
        exact hexh.hNoMarkSolo x hxM v hvDcur ⟨hvxCur, hno⟩
      obtain ⟨c', hc'Er, hvc'Cur⟩ := hex2
      have hvc' : G.Adj v c' := (hexh.hAdjC v hvDcur c' (mem_of_mem_erase hc'Er)).mp hvc'Cur
      have hpair : ({x, c'} : Finset (Fin n)) ⊆ nbrsIn G X0 v :=
        insert_subset hxNbr (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hexh.hCsub (mem_of_mem_erase hc'Er), hvc'⟩))
      have hvX2 : 2 ≤ degIn G X0 v := by
        have := card_le_card hpair; rwa [card_pair (mem_erase.mp hc'Er).1.symm] at this
      have hTot := (phaseToLocalState G env.st hd (mem_of_mem_erase env.hX) env.hStruct).hTot v
        (mem_sdiff.mpr ⟨hvD0, notMem_empty v⟩)
      simp only [degIn, nbrsIn, filter_empty, card_empty, add_zero] at hTot
      refine ⟨hvX2, ?_⟩
      change (D0.filter (G.Adj v)).card ≤ b - 1
      change 2 ≤ (X0.filter (G.Adj v)).card at hvX2
      have h1 : (D0.filter (G.Adj v)).card + (X0.filter (G.Adj v)).card ≤ b + 1 := hTot
      omega
    have hSoloOfFind : ∀ (v : Fin n) (H : Fin r) (p0 : Fin n),
        degIn G (colorClassOn U0 c0 H) v = 1 →
        p0 ∈ nbrsIn G (colorClassOn U0 c0 H) v →
        p0 ∈ colorClassOn U0 c0 H ∧ nbrsIn G (colorClassOn U0 c0 H) v = {p0} := fun v H p0 h1 hp0 => by
      refine ⟨((mem_nbrsIn G).mp hp0).1, ?_⟩
      exact Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hp0, fun z hz => card_le_one.mp (by unfold degIn at h1; omega) z hz p0 hp0⟩
    have hP0_ex : ∀ v ∈ D0, ∀ H ∈ Hs, degIn G (colorClassOn U0 c0 H) v = 1 →
        ∃ p0 ∈ colorClassOn U0 c0 H, nbrsIn G (colorClassOn U0 c0 H) v = {p0} := fun v _ H _ h1 => by
      obtain ⟨p0, hp0⟩ := card_pos.mp (by unfold degIn at h1; omega : 0 < (nbrsIn G (colorClassOn U0 c0 H) v).card)
      exact ⟨p0, hSoloOfFind v H p0 h1 hp0⟩
    set res := (D0.sort (· ≤ ·)).findSome? (fun v =>
      (Hs.sort (· ≤ ·)).findSome? fun H =>
        if 0 < lam v ∧ degIn G (colorClassOn U0 c0 H) v = 1 then
          match CompUtil.findFin (fun p => p ∈ nbrsIn G (colorClassOn U0 c0 H) v) with
          | none => none
          | some ⟨p0, _⟩ =>
            match runOneTrial_fn G (s := s) V A hB hs hb oracle H v p0 none with
            | TrialRes.exit ex ot => some (DescentOut.exit ex ot)
            | TrialRes.drop hs' => some (DescentOut.drop hs')
            | TrialRes.fail _ _ hist0 =>
              if degIn G D0 v = 0 then
                let avoid := if h2 : 2 ≤ hist0.length then some (hist0[hist0.length - 2]'(by omega)).dep else none
                match runOneTrial_fn G (s := s) V A hB hs hb oracle H v p0 avoid with
                | TrialRes.exit ex ot => some (DescentOut.exit ex ot)
                | TrialRes.drop hs' => some (DescentOut.drop hs')
                | TrialRes.fail _ _ _ => none
              else none
        else none)
    change match (match res with | some out => out | none => DescentOut.exit (PhaseExit.equal c0) none) with
      | DescentOut.exit ex ot => ex.Valid G V A s ∧ OracleTreeOk b hs.D.card s ot
      | DescentOut.drop hs' =>
        hs'.Valid G V A b s ∧
        hs'.S = hs.S ∧ hs'.X = hs.X ∧ hs'.Hs = hs.Hs ∧ hs'.omitW = hs.omitW ∧
        colorClassOn (V \ hs'.D) hs'.c hs.X = colorClassOn (V \ hs.D) hs.c hs.X ∧
        potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G hs'.D) b <
          potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G hs.D) b
    cases hres : res with
    | some out =>
      dsimp only
      obtain ⟨v, hvMem, hvRes⟩ := List.exists_of_findSome?_eq_some hres
      have hvD0 : v ∈ D0 := (Finset.mem_sort (· ≤ ·)).mp hvMem
      obtain ⟨H, hHMem, hHRes⟩ := List.exists_of_findSome?_eq_some hvRes
      have hH : H ∈ Hs := (Finset.mem_sort (· ≤ ·)).mp hHMem
      by_cases hcond : 0 < lam v ∧ degIn G (colorClassOn U0 c0 H) v = 1
      · rw [ite_eq_left hcond] at hHRes
        obtain ⟨hpos, hdeg1⟩ := hcond
        cases hfp0 : CompUtil.findFin (fun p => p ∈ nbrsIn G (colorClassOn U0 c0 H) v) with
        | none => rw [hfp0] at hHRes; cases hHRes
        | some wp0 =>
          rw [hfp0] at hHRes; dsimp only at hHRes
          obtain ⟨p0, hp0N⟩ := wp0
          obtain ⟨hp0H0, hsolo0⟩ := hSoloOfFind v H p0 hdeg1 hp0N
          have ht0 := runOneTrial_fn_spec G (hB := hB) hval hb hd oracle none hH hvD0
            (hCharged v hvD0 hpos).2 hp0H0 hsolo0 (by simp) hpos
          cases htr0 : runOneTrial_fn G (s := s) V A hB hs hb oracle H v p0 none with
          | exit ex ot =>
            rw [htr0] at hHRes ht0; simp only [Option.some.injEq] at hHRes; subst hHRes; exact ht0
          | drop hs' =>
            rw [htr0] at hHRes ht0; simp only [Option.some.injEq] at hHRes; subst hHRes; exact ht0
          | fail c' D' hist0 =>
            rw [htr0] at hHRes; dsimp only at hHRes
            by_cases ht0deg : degIn G D0 v = 0
            · rw [ite_eq_left ht0deg] at hHRes
              set avoid := if h2 : 2 ≤ hist0.length then some (hist0[hist0.length - 2]'(by omega)).dep else none
              have ht1 := runOneTrial_fn_spec G (hB := hB) hval hb hd oracle avoid hH hvD0
                (hCharged v hvD0 hpos).2 hp0H0 hsolo0 (fun _ => ht0deg) hpos
              cases htr1 : runOneTrial_fn G (s := s) V A hB hs hb oracle H v p0 avoid with
              | exit ex ot =>
                rw [htr1] at hHRes ht1; simp only [Option.some.injEq] at hHRes; subst hHRes; exact ht1
              | drop hs' =>
                rw [htr1] at hHRes ht1; simp only [Option.some.injEq] at hHRes; subst hHRes; exact ht1
              | fail _ _ _ =>
                rw [htr1] at hHRes; cases hHRes
            · rw [ite_eq_right ht0deg] at hHRes; cases hHRes
      · rw [ite_eq_right hcond] at hHRes; cases hHRes
    | none =>
      exfalso
      have hAllFails : ∀ (v : Fin n) (hv : v ∈ D0) (H : Fin r) (hH : H ∈ Hs)
          (hp : 0 < lam v) (hd1 : degIn G (colorClassOn U0 c0 H) v = 1),
          ∃ f0 : TrialFailure (s := s) G V D0 A env.S H X b c0 v none,
            (degIn G D0 v = 0 →
              Nonempty (TrialFailure (s := s) G V D0 A env.S H X b c0 v
                (if h2 : 2 ≤ (f0.rec0 :: f0.tl).length then
                  some ((f0.rec0 :: f0.tl)[(f0.rec0 :: f0.tl).length - 2]'(by omega)).dep
                else none))) := by
        intro v hv H hH hp hd1
        have hvN := List.findSome?_eq_none_iff.mp hres v ((Finset.mem_sort (· ≤ ·)).mpr hv)
        have hHN := List.findSome?_eq_none_iff.mp hvN H ((Finset.mem_sort (· ≤ ·)).mpr hH)
        rw [ite_eq_left ⟨hp, hd1⟩] at hHN
        cases hfp0 : CompUtil.findFin (fun p => p ∈ nbrsIn G (colorClassOn U0 c0 H) v) with
        | none =>
          obtain ⟨p1, hp1⟩ := card_pos.mp (by unfold degIn at hd1; omega : 0 < (nbrsIn G (colorClassOn U0 c0 H) v).card)
          exact ((CompUtil.findFin_eq_none_iff _).mp hfp0 p1 hp1).elim
        | some wp0 =>
          rw [hfp0] at hHN; dsimp only at hHN
          obtain ⟨p0, hp0N⟩ := wp0
          obtain ⟨hp0H0, hsolo0⟩ := hSoloOfFind v H p0 hd1 hp0N
          have ht0 := runOneTrial_fn_spec G (hB := hB) hval hb hd oracle none hH hv
            (hCharged v hv hp).2 hp0H0 hsolo0 (by simp) hp
          cases htr0 : runOneTrial_fn G (s := s) V A hB hs hb oracle H v p0 none with
          | exit ex ot => rw [htr0] at hHN; simp at hHN
          | drop hs' => rw [htr0] at hHN; simp at hHN
          | fail c' D' hist0 =>
            rw [htr0] at hHN ht0; dsimp only at hHN ht0
            obtain ⟨rec0, tl, hhistEq, ⟨⟨tf0, _, _, hrec0, htl0⟩⟩⟩ := ht0
            refine ⟨tf0, fun ht0deg => ?_⟩
            rw [ite_eq_left ht0deg] at hHN
            have hLenEq : hist0 = tf0.rec0 :: tf0.tl := by rw [hhistEq, hrec0, htl0]
            set avoid := if h2 : 2 ≤ hist0.length then some (hist0[hist0.length - 2]'(by omega)).dep else none
            have hAvEq : avoid = if h2 : 2 ≤ (tf0.rec0 :: tf0.tl).length then
                some ((tf0.rec0 :: tf0.tl)[(tf0.rec0 :: tf0.tl).length - 2]'(by omega)).dep else none := by
              subst hLenEq; rfl
            have ht1 := runOneTrial_fn_spec G (hB := hB) hval hb hd oracle avoid hH hv
              (hCharged v hv hp).2 hp0H0 hsolo0 (fun _ => ht0deg) hp
            cases htr1 : runOneTrial_fn G (s := s) V A hB hs hb oracle H v p0 avoid with
            | exit ex ot => rw [htr1] at hHN; simp at hHN
            | drop hs' => rw [htr1] at hHN; simp at hHN
            | fail c1 D1 hist1 =>
              rw [htr1] at ht1
              obtain ⟨_, _, _, ⟨⟨tf1, _⟩⟩⟩ := ht1
              exact ⟨hAvEq ▸ tf1⟩
      let getFail0 : (v : Fin n) → (H : Fin r) → v ∈ D0 → H ∈ Hs → 0 < lam v →
          degIn G (colorClassOn U0 c0 H) v = 1 →
          TrialFailure (s := s) G V D0 A env.S H X b c0 v none :=
        fun v H hv hH hp hd1 => Classical.choose (hAllFails v hv H hH hp hd1)
      let avoidOf : (v : Fin n) → (H : Fin r) → v ∈ D0 → H ∈ Hs → 0 < lam v →
          degIn G (colorClassOn U0 c0 H) v = 1 → Option (Fin n) :=
        fun v H hv hH hp hd1 =>
          let f0 := getFail0 v H hv hH hp hd1
          if h2 : 2 ≤ (f0.rec0 :: f0.tl).length then
            some ((f0.rec0 :: f0.tl)[(f0.rec0 :: f0.tl).length - 2]'(by omega)).dep
          else none
      let getFail1 : (v : Fin n) → (H : Fin r) → (hv : v ∈ D0) → (hH : H ∈ Hs) →
          (hp : 0 < lam v) → (hd1 : degIn G (colorClassOn U0 c0 H) v = 1) →
          degIn G D0 v = 0 →
          TrialFailure (s := s) G V D0 A env.S H X b c0 v (avoidOf v H hv hH hp hd1) :=
        fun v H hv hH hp hd1 ht0 => Classical.choice (Classical.choose_spec (hAllFails v hv H hH hp hd1) ht0)
      -- Build the Finset `Trials : Finset (Fin n × Fin r × Fin 2)`!
      set Trials : Finset (Fin n × Fin r × Fin 2) :=
        (D0 ×ˢ (Hs ×ˢ (univ : Finset (Fin 2)))).filter fun tr =>
          0 < lam tr.1 ∧ degIn G (colorClassOn U0 c0 tr.2.1) tr.1 = 1 ∧
          (tr.2.2 = 0 ∨ degIn G D0 tr.1 = 0)
      let getFail : (tr : Fin n × Fin r × Fin 2) → tr ∈ Trials →
          Σ av : Option (Fin n), TrialFailure (s := s) G V D0 A env.S tr.2.1 X b c0 tr.1 av :=
        fun tr htr =>
          let h1 := mem_filter.mp htr
          let hv := (mem_product.mp h1.1).1
          let hH := (mem_product.mp (mem_product.mp h1.1).2).1
          let hp := h1.2.1
          let hd1 := h1.2.2.1
          if h0 : tr.2.2 = 0 then
            ⟨none, getFail0 tr.1 tr.2.1 hv hH hp hd1⟩
          else
            let ht0 : degIn G D0 tr.1 = 0 := h1.2.2.2.resolve_left h0
            ⟨avoidOf tr.1 tr.2.1 hv hH hp hd1, getFail1 tr.1 tr.2.1 hv hH hp hd1 ht0⟩
      -- Define end insertion `zOf`, final departure `uOf`, history `histOf` on `Trials`!
      let zOf : Fin n × Fin r × Fin 2 → Fin n := fun tr =>
        if h : tr ∈ Trials then (getFail tr h).2.rec0.ins else tr.1
      let uOf : Fin n × Fin r × Fin 2 → Fin n := fun tr =>
        if h : tr ∈ Trials then (getFail tr h).2.rec0.dep else tr.1
      set k := Hs.card - b + 2
      have hk2 : 2 ≤ k := by have := env.hHge; omega
      -- (A) Lower bound on LHS: `k * ∑ x ∈ F, d0 x * (d0 x - b - 2) ≤ ∑ tr ∈ Trials, lam tr.1`!
      have hLHS_trials : ∀ v ∈ D0, k * lam v ≤ ∑ tr ∈ Trials.filter (fun tr => tr.1 = v), lam tr.1 := by
        intro v hvD0
        by_cases hp : lam v = 0
        · rw [hp, mul_zero]; exact Nat.zero_le _
        · have hpos : 0 < lam v := Nat.pos_of_ne_zero hp
          have hsoloGe := solo_helpers_lower_bound G env.st hd env.hX env.hHs env.hXnotHs hvD0 (hCharged v hvD0 hpos).1
          set SoloH := Hs.filter fun H => degIn G (colorClassOn U0 c0 H) v = 1
          have hCardGe : k ≤ (Trials.filter (fun tr => tr.1 = v)).card := by
            by_cases ht0 : degIn G D0 v = 0
            · have hsub : SoloH.biUnion (fun H => ({(v, H, 0), (v, H, 1)} : Finset (Fin n × Fin r × Fin 2))) ⊆
                  Trials.filter (fun tr => tr.1 = v) := by
                intro tr htr
                obtain ⟨H, hH, htrH⟩ := mem_biUnion.mp htr
                obtain ⟨hHHs, hHd1⟩ := mem_filter.mp hH
                rcases mem_insert.mp htrH with rfl | h1
                · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hvD0, mem_product.mpr ⟨hHHs, mem_univ _⟩⟩,
                    hpos, hHd1, Or.inl rfl⟩, rfl⟩
                · rw [mem_singleton.mp h1]
                  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hvD0, mem_product.mpr ⟨hHHs, mem_univ _⟩⟩,
                    hpos, hHd1, Or.inr ht0⟩, rfl⟩
              have hbiCard : (SoloH.biUnion (fun H => ({(v, H, 0), (v, H, 1)} : Finset (Fin n × Fin r × Fin 2)))).card =
                  2 * SoloH.card := by
                rw [card_biUnion]
                · simp [Nat.mul_comm]
                · intro H1 _ H2 _ hne
                  exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
                    simp only [mem_insert, mem_singleton] at hx1 hx2
                    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact hne (by simpa using congrArg (fun p => p.2.1) h)
              have hle := card_le_card hsub
              rw [hbiCard] at hle
              have hsg : degIn G D0 v + Hs.card + 1 ≤ b + SoloH.card := hsoloGe
              have hkdef : k = Hs.card - b + 2 := rfl
              have hHge : b ≤ Hs.card := env.hHge
              omega
            · have hsub : SoloH.image (fun H => (v, H, (0 : Fin 2))) ⊆ Trials.filter (fun tr => tr.1 = v) := by
                intro tr htr
                obtain ⟨H, hH, rfl⟩ := mem_image.mp htr
                obtain ⟨hHHs, hHd1⟩ := mem_filter.mp hH
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hvD0, mem_product.mpr ⟨hHHs, mem_univ _⟩⟩,
                  hpos, hHd1, Or.inl rfl⟩, rfl⟩
              have hinj : Set.InjOn (fun H => (v, H, (0 : Fin 2))) (SoloH : Set (Fin r)) := fun _ _ _ _ e =>
                congrArg (fun p => p.2.1) e
              have hle := card_le_card hsub
              rw [card_image_of_injOn hinj] at hle
              have ht1 : 1 ≤ degIn G D0 v := Nat.pos_of_ne_zero ht0
              have hsg : degIn G D0 v + Hs.card + 1 ≤ b + SoloH.card := hsoloGe
              have hkdef : k = Hs.card - b + 2 := rfl
              have hHge : b ≤ Hs.card := env.hHge
              omega
          have hsumEq : ∑ tr ∈ Trials.filter (fun tr => tr.1 = v), lam tr.1 =
              (Trials.filter (fun tr => tr.1 = v)).card * lam v := by
            rw [sum_congr rfl (fun tr htr => by rw [(mem_filter.mp htr).2]), sum_const, smul_eq_mul]
          rw [hsumEq]; exact Nat.mul_le_mul_right _ hCardGe
      have hLHS_sum : k * ∑ x ∈ F, degIn G D0 x * (degIn G D0 x - b - 2) ≤ ∑ tr ∈ Trials, lam tr.1 := by
        have hdouble : ∑ x ∈ F, degIn G D0 x * (degIn G D0 x - b - 2) = ∑ v ∈ D0, lam v := by
          have hFext : ∑ x ∈ F, degIn G D0 x * (degIn G D0 x - b - 2) =
              ∑ x ∈ X0, degIn G D0 x * (degIn G D0 x - b - 2) := by
            refine sum_subset (filter_subset _ _) fun x hxX0 hxNotF => ?_
            have : degIn G D0 x < b + 2 := by
              by_contra hge; exact hxNotF (mem_filter.mpr ⟨hxX0, Nat.not_lt.mp hge⟩)
            have h0 : degIn G D0 x - b - 2 = 0 := by omega
            rw [h0, mul_zero]
          rw [hFext]
          calc ∑ x ∈ X0, degIn G D0 x * (degIn G D0 x - b - 2)
              = ∑ x ∈ X0, ∑ _v ∈ nbrsIn G D0 x, (degIn G D0 x - b - 2) := by
                  refine sum_congr rfl fun x _ => ?_; simp [degIn]
            _ = ∑ x ∈ X0, ∑ v ∈ D0, if G.Adj x v then degIn G D0 x - b - 2 else 0 := by
                  refine sum_congr rfl fun x _ => ?_; rw [← sum_filter]; rfl
            _ = ∑ v ∈ D0, ∑ x ∈ X0, if G.Adj v x then degIn G D0 x - b - 2 else 0 := by
                  rw [sum_comm]; refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => by
                    simp [G.adj_comm]
            _ = ∑ v ∈ D0, lam v := by
                  refine sum_congr rfl fun v _ => ?_; rw [← sum_filter]; rfl
        rw [hdouble, mul_sum]
        calc ∑ v ∈ D0, k * lam v
            ≤ ∑ v ∈ D0, ∑ tr ∈ Trials.filter (fun tr => tr.1 = v), lam tr.1 := sum_le_sum hLHS_trials
          _ = ∑ tr ∈ Trials, lam tr.1 := by
              rw [← sum_fiberwise_of_maps_to (s := Trials) (t := D0) (g := fun tr => tr.1)
                (fun tr htr => (mem_product.mp (mem_filter.mp htr).1).1)]
      -- (B) Middle inequality: `∑ tr ∈ Trials, lam tr.1 ≤ ∑ tr ∈ Trials, mu (zOf tr)`!
      have hMid_sum : ∑ tr ∈ Trials, lam tr.1 ≤ ∑ tr ∈ Trials, mu (zOf tr) :=
        sum_le_sum fun tr htr => by
          simp only [zOf, dite_eq_left htr]
          exact (getFail tr htr).2.hLamLe
      -- (C) Every `zOf tr` lands in `UH := Hs.biUnion (fun H => usableClass U0 c0 env.omitW H)` with fiber `≤ b`!
      set UH := Hs.biUnion (fun H => usableClass U0 c0 env.omitW H)
      have hzInUH : ∀ tr ∈ Trials, zOf tr ∈ UH := fun tr htr => by
        simp only [zOf, dite_eq_left htr]
        set tf := (getFail tr htr).2
        have hH : tr.2.1 ∈ Hs := (mem_product.mp (mem_product.mp (mem_filter.mp htr).1).2).1
        have hzH0 : tf.rec0.ins ∈ colorClassOn U0 c0 tr.2.1 :=
          tf.hInssSub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨tf.rec0, List.mem_cons_self, rfl⟩))
        have hzImmov : tf.rec0.ins ∉ movable G U0 c0 A tr.2.1 := tf.hImmov tf.rec0 List.mem_cons_self
        refine mem_biUnion.mpr ⟨tr.2.1, hH, ?_⟩
        unfold usableClass
        cases hom : env.omitW tr.2.1 with
        | none => exact hzH0
        | some w =>
          refine mem_erase.mpr ⟨fun e => hzImmov (e ▸ env.omit_movable G hH hom), hzH0⟩
      -- Crucial fiber bound: for every `z ∈ UH`, `(Trials.filter (zOf · = z)).card ≤ b`!
      have hFiberLe : ∀ z ∈ UH, (Trials.filter (fun tr => zOf tr = z)).card ≤ b := by
        intro z hzUH
        obtain ⟨H, hHHs, hzUse⟩ := mem_biUnion.mp hzUH
        have hzH0 : z ∈ colorClassOn U0 c0 H := usableClass_subset U0 c0 env.omitW H hzUse
        set Fib := Trials.filter (fun tr => zOf tr = z)
        have hFibH : ∀ tr ∈ Fib, tr.2.1 = H := fun tr htr => by
          obtain ⟨htrT, hzeq⟩ := mem_filter.mp htr
          simp only [zOf, dite_eq_left htrT] at hzeq
          have hzInTr : z ∈ colorClassOn U0 c0 tr.2.1 :=
            hzeq ▸ (getFail tr htrT).2.hInssSub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))
          exact (mem_filter.mp hzInTr).2.symm.trans (mem_filter.mp hzH0).2
        -- Case A: some `tr0 ∈ Fib` is a direct end (`tl = []`) from an isolate (`degIn G D0 tr0.1 = 0`)!
        by_cases hIsoDirect : ∃ (tr0 : Fin n × Fin r × Fin 2) (h0 : tr0 ∈ Trials),
            zOf tr0 = z ∧ degIn G D0 tr0.1 = 0 ∧ (getFail tr0 h0).2.tl = []
        · obtain ⟨tr0, htr0T, hz0eq, ht0, htl0⟩ := hIsoDirect
          have htr0H : tr0.2.1 = H := hFibH tr0 (mem_filter.mpr ⟨htr0T, hz0eq⟩)
          have hv0D0 : tr0.1 ∈ D0 := (mem_product.mp (mem_filter.mp htr0T).1).1
          have hv0pos : 0 < lam tr0.1 := (mem_filter.mp htr0T).2.1
          have hv0X2 : 2 ≤ degIn G X0 tr0.1 := (hCharged tr0.1 hv0D0 hv0pos).1
          have hv0Hsolo : nbrsIn G (colorClassOn U0 c0 H) tr0.1 = {z} := by
            rcases tr0 with ⟨v0, H0', i0⟩
            dsimp only at htr0H hz0eq ht0 htl0 hv0D0 hv0pos hv0X2
            subst H0'
            have hdeg1 : degIn G (colorClassOn U0 c0 H) v0 = 1 := (mem_filter.mp htr0T).2.2.1
            obtain ⟨p0, hp0H0, hsolo0⟩ := hP0_ex v0 hv0D0 H hHHs hdeg1
            have hv0p0 : G.Adj v0 p0 := ((mem_nbrsIn G).mp (hsolo0.symm ▸ mem_singleton_self p0)).2
            set tf0 := (getFail (v0, H, i0) htr0T).2
            have hHeq' : colorClassOn (V \ tf0.D') tf0.c' H =
                (colorClassOn U0 c0 H \ ([tf0.rec0].map ChainRec.ins).toFinset) ∪ ([tf0.rec0].map ChainRec.dep).toFinset := by
              have h1 := tf0.hHeq; rw [htl0] at h1; exact h1
            have hLast' : ([tf0.rec0]).getLast?.map ChainRec.dep = some v0 := by
              have h1 := tf0.hLast; rw [htl0] at h1; exact h1
            have hinsEq := (singleton_hist_ins_eq G tf0.st' hp0H0 hv0p0 hHeq' hLast').2
            have hz_eq_r : tf0.rec0.ins = z := by
              simp only [zOf, dite_eq_left htr0T] at hz0eq; exact hz0eq
            rw [hsolo0, ← hinsEq, hz_eq_r]
          have hFibSub : Fib ⊆ {(tr0.1, H, 0), (tr0.1, H, 1)} := by
            intro tr htr
            obtain ⟨htrT, hzeq⟩ := mem_filter.mp htr
            have htrH : tr.2.1 = H := hFibH tr htr
            rcases tr with ⟨v, H', idx⟩
            dsimp only at htrH
            subst H'
            have htrV : v = tr0.1 := by
              by_contra hneV
              set tf := (getFail (v, H, idx) htrT).2
              have hXneH' : X ∈ A.erase H := mem_erase.mpr ⟨fun e => env.hXnotHs (by rw [show env.X = H from e]; exact hHHs), mem_of_mem_erase env.hX⟩
              have hv0NotDeps : tr0.1 ∉ ((tf.rec0 :: tf.tl).map ChainRec.dep).toFinset := by
                intro hmem
                obtain ⟨rec, hrec, hrecDep⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
                have hdeg1 := nonlast_dep_deg_X_eq_one G hXneH' tf.hHistOk tf.hLast rec hrec (hrecDep.symm ▸ Ne.symm hneV)
                rw [hrecDep] at hdeg1
                have : colorClassOn (V \ D0) c0 X = X0 := rfl; rw [this] at hdeg1; omega
              have hv0InD' : tr0.1 ∈ tf.D' := tf.hDeq ▸ mem_union_left _ (mem_sdiff.mpr ⟨hv0D0, hv0NotDeps⟩)
              have hzeq' : tf.rec0.ins = z := by simp only [zOf, dite_eq_left htrT] at hzeq; exact hzeq
              have hnoAdj : ∀ d ∈ (tf.tl.map ChainRec.dep).toFinset, ¬ G.Adj tr0.1 d := fun d hd' hadj => by
                have hdD0 : d ∈ D0 := tf.hDepsSub (List.mem_toFinset.mpr (by
                  obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd')
                  exact List.mem_map.mpr ⟨rec, List.mem_cons_of_mem _ hrec, rfl⟩))
                have hpos : 1 ≤ degIn G D0 tr0.1 := card_pos.mpr ⟨d, (mem_nbrsIn G).mpr ⟨hdD0, hadj⟩⟩
                omega
              have hadjDep : G.Adj tf.rec0.dep tr0.1 :=
                tf.hnowF tr0.1 (mem_inter.mpr ⟨hv0InD', hv0D0⟩) (by rw [hzeq']; exact hv0Hsolo) hnoAdj
              have hdepD0 : tf.rec0.dep ∈ D0 :=
                tf.hDepsSub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨tf.rec0, List.mem_cons_self, rfl⟩))
              have hpos : 1 ≤ degIn G D0 tr0.1 := card_pos.mpr ⟨tf.rec0.dep, (mem_nbrsIn G).mpr ⟨hdepD0, hadjDep.symm⟩⟩
              omega
            subst v
            fin_cases idx
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
          exact (card_le_card hFibSub).trans ((card_insert_le _ _).trans (by simp; omega))
        · -- Case B: NO doubled isolate direct end in `Fib` → `uOf` is injective on `Fib` into `nbrsIn G D0 z`!
          push Not at hIsoDirect
          by_cases hFibEmpty : Fib = ∅
          · rw [hFibEmpty, card_empty]; exact Nat.zero_le b
          · obtain ⟨trRep, htrRep⟩ := nonempty_iff_ne_empty.mpr hFibEmpty
            have htrRepT : trRep ∈ Trials := (mem_filter.mp htrRep).1
            have htrRepH : trRep.2.1 = H := hFibH trRep htrRep
            have htrRepZ : (getFail trRep htrRepT).2.rec0.ins = z := by
              have := (mem_filter.mp htrRep).2; simp only [zOf, dite_eq_left htrRepT] at this; exact this
            have hzImmov : z ∉ movable G U0 c0 A H :=
              htrRepH ▸ htrRepZ ▸ (getFail trRep htrRepT).2.hImmov _ List.mem_cons_self
            have hzX2 : 2 ≤ degIn G X0 z := htrRepZ ▸ (getFail trRep htrRepT).2.hzX2
            have hXErH : X ∈ A.erase H := mem_erase.mpr ⟨fun e => env.hXnotHs (by rw [show env.X = H from e]; exact hHHs), mem_of_mem_erase env.hX⟩
            have hzDegLe : degIn G D0 z ≤ b :=
              deg_in_D_of_two_X G env.st hd (mem_of_mem_erase (env.hHs hHHs)) hXErH hzH0 hzImmov hzX2
            have hMaps : ∀ tr ∈ Fib, uOf tr ∈ nbrsIn G D0 z := fun tr htr => by
              obtain ⟨htrT, hzeq⟩ := mem_filter.mp htr
              have htrH : tr.2.1 = H := hFibH tr htr
              rcases tr with ⟨v, H', idx⟩
              dsimp only at htrH
              subst H'
              simp only [uOf, dite_eq_left htrT]
              simp only [zOf, dite_eq_left htrT] at hzeq
              set tf := (getFail (v, H, idx) htrT).2
              have huD0 : tf.rec0.dep ∈ D0 :=
                tf.hDepsSub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨tf.rec0, List.mem_cons_self, rfl⟩))
              have hadj : G.Adj z tf.rec0.dep := by
                cases htl : tf.tl with
                | nil =>
                  have hdeg1 : degIn G (colorClassOn U0 c0 H) v = 1 := (mem_filter.mp htrT).2.2.1
                  have hvD0 : v ∈ D0 := (mem_product.mp (mem_filter.mp htrT).1).1
                  obtain ⟨p0, hp0H0, hsolo0⟩ := hP0_ex v hvD0 H hHHs hdeg1
                  have hvp0 : G.Adj v p0 := ((mem_nbrsIn G).mp (hsolo0.symm ▸ mem_singleton_self p0)).2
                  have hHeq' : colorClassOn (V \ tf.D') tf.c' H =
                      (colorClassOn U0 c0 H \ ([tf.rec0].map ChainRec.ins).toFinset) ∪ ([tf.rec0].map ChainRec.dep).toFinset := by
                    have h1 := tf.hHeq; rw [htl] at h1; exact h1
                  have hLast' : ([tf.rec0]).getLast?.map ChainRec.dep = some v := by
                    have h1 := tf.hLast; rw [htl] at h1; exact h1
                  obtain ⟨hd_eq, hi_eq⟩ := singleton_hist_ins_eq G tf.st' hp0H0 hvp0 hHeq' hLast'
                  rw [hd_eq, ← hzeq, hi_eq]; exact hvp0.symm
                | cons r2 tl' =>
                  have hok := tf.hHistOk; rw [htl] at hok
                  have hHnbr : nbrsIn G (colorClassOn U0 c0 H) tf.rec0.dep = {r2.ins, tf.rec0.ins} :=
                    hok.1.2.2.2.2.2.2.2.1
                  have hzIn : tf.rec0.ins ∈ nbrsIn G (colorClassOn U0 c0 H) tf.rec0.dep := by
                    rw [hHnbr]; exact mem_insert_of_mem (mem_singleton_self _)
                  exact hzeq ▸ ((mem_nbrsIn G).mp hzIn).2.symm
              exact (mem_nbrsIn G).mpr ⟨huD0, hadj⟩
            have hInj : Set.InjOn uOf (Fib : Set (Fin n × Fin r × Fin 2)) := by
              intro tr1 h1 tr2 h2 hueq
              obtain ⟨h1T, hz1⟩ := mem_filter.mp h1
              obtain ⟨h2T, hz2⟩ := mem_filter.mp h2
              have h1H : tr1.2.1 = H := hFibH tr1 h1
              have h2H : tr2.2.1 = H := hFibH tr2 h2
              simp only [uOf, dite_eq_left h1T, dite_eq_left h2T] at hueq
              simp only [zOf, dite_eq_left h1T] at hz1
              simp only [zOf, dite_eq_left h2T] at hz2
              set tf1 := (getFail tr1 h1T).2
              set tf2 := (getFail tr2 h2T).2
              have hok1 : HistAdjOk G D0 (colorClassOn U0 c0 H) U0 c0 A H b (tf1.rec0 :: tf1.tl) := h1H ▸ tf1.hHistOk
              have hok2 : HistAdjOk G D0 (colorClassOn U0 c0 H) U0 c0 A H b (tf2.rec0 :: tf2.tl) := h2H ▸ tf2.hHistOk
              have hmapEq := hist_unique_of_final G hb hXErH (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
                hok1 hok2
                (fun v hv => by
                  have heq : some v = some tr1.1 := hv.symm.trans tf1.hLast
                  cases heq
                  exact (hCharged tr1.1 (mem_product.mp (mem_filter.mp h1T).1).1 (mem_filter.mp h1T).2.1).1)
                (fun v hv => by
                  have heq : some v = some tr2.1 := hv.symm.trans tf2.hLast
                  cases heq
                  exact (hCharged tr2.1 (mem_product.mp (mem_filter.mp h2T).1).1 (mem_filter.mp h2T).2.1).1)
                (fun a b ha hb' => by cases ha; cases hb'; exact ⟨hueq, hz1.trans hz2.symm⟩)
              have hvEq : tr1.1 = tr2.1 := by
                have hL1 : ((tf1.rec0 :: tf1.tl).map (fun rec => (rec.dep, rec.ins))).getLast?.map Prod.fst = some tr1.1 := by
                  rw [List.getLast?_map, Option.map_map]; exact tf1.hLast
                have hL2 : ((tf2.rec0 :: tf2.tl).map (fun rec => (rec.dep, rec.ins))).getLast?.map Prod.fst = some tr2.1 := by
                  rw [List.getLast?_map, Option.map_map]; exact tf2.hLast
                rw [hmapEq] at hL1; exact Option.some.inj (hL1.symm.trans hL2)
              -- Prove `tr1.2.2 = tr2.2.2`!
              have hidxEq : tr1.2.2 = tr2.2.2 := by
                have hNot01 : ∀ (t0 t1 : Fin n × Fin r × Fin 2) (ht0T : t0 ∈ Trials) (ht1T : t1 ∈ Trials),
                    t0.1 = t1.1 → t0.2.1 = H → t1.2.1 = H → zOf t0 = z →
                    t0.2.2 = 0 → t1.2.2 = 1 →
                    ((getFail t0 ht0T).2.rec0 :: (getFail t0 ht0T).2.tl).map (fun rec => (rec.dep, rec.ins)) ≠
                    ((getFail t1 ht1T).2.rec0 :: (getFail t1 ht1T).2.tl).map (fun rec => (rec.dep, rec.ins)) := by
                  intro t0 t1 ht0T ht1T hv01 hH0 hH1 hz0 hi0 hi1 heqMap
                  have ht0_deg0 : degIn G D0 t0.1 = 0 := by
                    have := (mem_filter.mp ht1T).2.2.2.resolve_left (by rw [hi1]; decide)
                    exact hv01 ▸ this
                  have htl0_ne : (getFail t0 ht0T).2.tl ≠ [] := hIsoDirect t0 ht0T hz0 ht0_deg0
                  have hlen0 : 2 ≤ ((getFail t0 ht0T).2.rec0 :: (getFail t0 ht0T).2.tl).length := by
                    cases h : (getFail t0 ht0T).2.tl with
                    | nil => exact (htl0_ne h).elim
                    | cons _ _ => simp
                  have hlenEq : ((getFail t0 ht0T).2.rec0 :: (getFail t0 ht0T).2.tl).length =
                      ((getFail t1 ht1T).2.rec0 :: (getFail t1 ht1T).2.tl).length := by
                    have := congrArg List.length heqMap; simpa using this
                  have hlen1 : 2 ≤ ((getFail t1 ht1T).2.rec0 :: (getFail t1 ht1T).2.tl).length := hlenEq ▸ hlen0
                  have h1_ne0 : t1.2.2 ≠ 0 := by rw [hi1]; decide
                  rcases t0 with ⟨v0, H0', i0⟩
                  rcases t1 with ⟨v1, H1', i1⟩
                  dsimp only at hv01 hH0 hH1 hi0 hi1 h1_ne0 hlen0 hlen1 hlenEq heqMap
                  subst v1; subst H1'; subst H0'; subst i0; subst i1
                  have hv0D0' : v0 ∈ D0 := (mem_product.mp (mem_filter.mp ht1T).1).1
                  have hHHs' : H ∈ Hs := (mem_product.mp (mem_product.mp (mem_filter.mp ht1T).1).2).1
                  have hp' : 0 < lam v0 := (mem_filter.mp ht1T).2.1
                  have hd1' : degIn G (colorClassOn U0 c0 H) v0 = 1 := (mem_filter.mp ht1T).2.2.1
                  have h1_av : (getFail (v0, H, 1) ht1T).1 = avoidOf v0 H hv0D0' hHHs' hp' hd1' := by
                    simp only [getFail, dite_eq_right h1_ne0]
                  set L0 := (getFail (v0, H, 0) ht0T).2.rec0 :: (getFail (v0, H, 0) ht0T).2.tl
                  set L1 := (getFail (v0, H, 1) ht1T).2.rec0 :: (getFail (v0, H, 1) ht1T).2.tl
                  have hL0_eq : L0 = (getFail0 v0 H hv0D0' hHHs' hp' hd1').rec0 ::
                      (getFail0 v0 H hv0D0' hHHs' hp' hd1').tl := by
                    change (getFail (v0, H, 0) ht0T).2.rec0 :: (getFail (v0, H, 0) ht0T).2.tl = _
                    simp only [getFail]
                    rw [dite_eq_left rfl]
                  have havSome : (getFail (v0, H, 1) ht1T).1 = some (L0[L0.length - 2]'(by omega)).dep := by
                    rw [h1_av]
                    unfold avoidOf
                    have hlen0' : 2 ≤ ((getFail0 v0 H hv0D0' hHHs' hp' hd1').rec0 ::
                        (getFail0 v0 H hv0D0' hHHs' hp' hd1').tl).length := hL0_eq ▸ hlen0
                    rw [dite_eq_left hlen0']
                    congr 1
                  have hneDep : (L1[L1.length - 2]'(by omega)).dep ≠ (L0[L0.length - 2]'(by omega)).dep :=
                    (getFail (v0, H, 1) ht1T).2.hAvoidOk _ havSome hlen1
                  have hidxSame : (L0.map (fun rec => (rec.dep, rec.ins)))[L0.length - 2]'(by simp; omega) =
                      (L1.map (fun rec => (rec.dep, rec.ins)))[L1.length - 2]'(by simp; omega) := by
                    have h1' : (L0.map (fun rec => (rec.dep, rec.ins)))[L0.length - 2]'(by simp; omega) =
                        (L1.map (fun rec => (rec.dep, rec.ins)))[L0.length - 2]'(by simp [← hlenEq]; omega) := by
                      simp only [heqMap]
                    rw [h1']; congr 1; omega
                  simp only [List.getElem_map] at hidxSame
                  exact hneDep (congrArg Prod.fst hidxSame).symm
                have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by fin_cases i <;> simp
                rcases hfin2 tr1.2.2 with h0 | h1 <;> rcases hfin2 tr2.2.2 with h0' | h1'
                · exact h0.trans h0'.symm
                · exact (hNot01 tr1 tr2 h1T h2T hvEq h1H h2H (by simp only [zOf, dite_eq_left h1T]; exact hz1) h0 h1' hmapEq).elim
                · exact (hNot01 tr2 tr1 h2T h1T hvEq.symm h2H h1H (by simp only [zOf, dite_eq_left h2T]; exact hz2) h0' h1 hmapEq.symm).elim
                · exact h1.trans h1'.symm
              rcases tr1 with ⟨v1, H1', i1⟩; rcases tr2 with ⟨v2, H2', i2⟩
              dsimp only at hvEq h1H h2H hidxEq
              rw [hvEq, h1H, h2H, hidxEq]
            calc Fib.card = (Fib.image uOf).card := (card_image_of_injOn hInj).symm
              _ ≤ (nbrsIn G D0 z).card := card_le_card (image_subset_iff.mpr hMaps)
              _ ≤ b := hzDegLe
      -- (D) Upper bound on RHS: `∑ tr ∈ Trials, mu (zOf tr) ≤ b * ∑ x ∈ F, (2 * b + k - d0 x) * (d0 x - b - 1)`!
      have hDegUH : ∀ x ∈ X0, degIn G D0 x + degIn G UH x ≤ 2 * b + k := by
        intro x hxX0
        have hdb := (env.degree_bounds G hd).1 x hxX0
        have hSumEq : ∑ H ∈ Hs, degIn G (usableClass U0 c0 env.omitW H) x = degIn G UH x := by
          unfold degIn nbrsIn
          have heq : UH.filter (G.Adj x) = Hs.biUnion (fun H => (usableClass U0 c0 env.omitW H).filter (G.Adj x)) := by
            ext u; simp only [UH, mem_filter, mem_biUnion]
            exact ⟨fun ⟨⟨H, hH, hu⟩, ha⟩ => ⟨H, hH, hu, ha⟩, fun ⟨H, hH, hu, ha⟩ => ⟨⟨H, hH, hu⟩, ha⟩⟩
          rw [heq, card_biUnion]
          intro H1 _ H2 _ hne
          refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
          have h1 := (mem_filter.mp (usableClass_subset U0 c0 env.omitW H1 (mem_filter.mp hu1).1)).2
          have h2 := (mem_filter.mp (usableClass_subset U0 c0 env.omitW H2 (mem_filter.mp hu2).1)).2
          exact hne (h1.symm.trans h2)
        have hHge : b ≤ Hs.card := env.hHge
        have hdb' : degIn G D0 x + degIn G UH x ≤ b + Hs.card + 2 := by
          rw [← hSumEq]; exact hdb
        have hkdef : k = Hs.card - b + 2 := rfl
        omega
      have hRHS_sum : ∑ tr ∈ Trials, mu (zOf tr) ≤
          b * ∑ x ∈ F, (2 * b + k - degIn G D0 x) * (degIn G D0 x - b - 1) := by
        have hstep1 : ∑ tr ∈ Trials, mu (zOf tr) ≤ b * ∑ z ∈ UH, mu z := by
          rw [← sum_fiberwise_of_maps_to (s := Trials) (t := UH) (g := zOf) hzInUH, mul_sum]
          refine sum_le_sum fun z hzUH => ?_
          have heq : ∑ tr ∈ Trials.filter (fun tr => zOf tr = z), mu (zOf tr) =
              (Trials.filter (fun tr => zOf tr = z)).card * mu z := by
            rw [sum_congr rfl (fun tr htr => by rw [(mem_filter.mp htr).2]), sum_const, smul_eq_mul]
          rw [heq]; exact Nat.mul_le_mul_right _ (hFiberLe z hzUH)
        have hstep2 : ∑ z ∈ UH, mu z = ∑ x ∈ F, degIn G UH x * (degIn G D0 x - b - 1) := by
          have hFext : ∑ x ∈ F, degIn G UH x * (degIn G D0 x - b - 1) =
              ∑ x ∈ X0, degIn G UH x * (degIn G D0 x - b - 1) := by
            refine sum_subset (filter_subset _ _) fun x hxX0 hxNotF => ?_
            have : degIn G D0 x < b + 2 := by
              by_contra hge; exact hxNotF (mem_filter.mpr ⟨hxX0, Nat.not_lt.mp hge⟩)
            have h0 : degIn G D0 x - b - 1 = 0 := by omega
            rw [h0, mul_zero]
          rw [hFext]
          calc ∑ z ∈ UH, mu z
              = ∑ z ∈ UH, ∑ x ∈ X0, if G.Adj z x then degIn G D0 x - b - 1 else 0 := by
                  refine sum_congr rfl fun z _ => ?_; rw [← sum_filter]; rfl
            _ = ∑ x ∈ X0, ∑ z ∈ UH, if G.Adj x z then degIn G D0 x - b - 1 else 0 := by
                  rw [sum_comm]; refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => by
                    simp [G.adj_comm]
            _ = ∑ x ∈ X0, ∑ _z ∈ nbrsIn G UH x, (degIn G D0 x - b - 1) := by
                  refine sum_congr rfl fun x _ => ?_; rw [← sum_filter]; rfl
            _ = ∑ x ∈ X0, degIn G UH x * (degIn G D0 x - b - 1) := by
                  refine sum_congr rfl fun x _ => ?_; simp [degIn]
        calc ∑ tr ∈ Trials, mu (zOf tr)
            ≤ b * ∑ z ∈ UH, mu z := hstep1
          _ = b * ∑ x ∈ F, degIn G UH x * (degIn G D0 x - b - 1) := by rw [hstep2]
          _ ≤ b * ∑ x ∈ F, (2 * b + k - degIn G D0 x) * (degIn G D0 x - b - 1) :=
              Nat.mul_le_mul_left b (sum_le_sum fun x hxF =>
                Nat.mul_le_mul_right _ (by have := hDegUH x (mem_filter.mp hxF).1; omega))
      -- (E) Cast `hLHS_sum ≤ hMid_sum ≤ hRHS_sum` to `ℤ` and apply `FixedCounting.strict_descent`!
      have hNatIneq : ∑ x ∈ F, k * degIn G D0 x * (degIn G D0 x - b - 2) ≤
          ∑ x ∈ F, b * (2 * b + k - degIn G D0 x) * (degIn G D0 x - b - 1) := by
        have h1 := (hLHS_sum.trans hMid_sum).trans hRHS_sum
        rw [mul_sum, mul_sum] at h1
        simpa [Nat.mul_assoc] using h1
      have hIntIneq : (∑ x ∈ F, (k : ℤ) * (degIn G D0 x : ℤ) * ((degIn G D0 x : ℤ) - (b : ℤ) - 2)) ≤
          ∑ x ∈ F, (b : ℤ) * (2 * (b : ℤ) + (k : ℤ) - (degIn G D0 x : ℤ)) * ((degIn G D0 x : ℤ) - (b : ℤ) - 1) := by
        have hcast : ((∑ x ∈ F, k * degIn G D0 x * (degIn G D0 x - b - 2) : ℕ) : ℤ) ≤
            ((∑ x ∈ F, b * (2 * b + k - degIn G D0 x) * (degIn G D0 x - b - 1) : ℕ) : ℤ) := by
          exact_mod_cast hNatIneq
        push_cast at hcast
        have hL : (∑ x ∈ F, (k : ℤ) * (degIn G D0 x : ℤ) * (((degIn G D0 x - b - 2 : ℕ) : ℤ))) =
            ∑ x ∈ F, (k : ℤ) * (degIn G D0 x : ℤ) * ((degIn G D0 x : ℤ) - (b : ℤ) - 2) := by
          refine sum_congr rfl fun x hxF => ?_
          have hge : b + 2 ≤ degIn G D0 x := (mem_filter.mp hxF).2
          have hsub : ((degIn G D0 x - b - 2 : ℕ) : ℤ) = (degIn G D0 x : ℤ) - (b : ℤ) - 2 := by omega
          rw [hsub]
        have hR : (∑ x ∈ F, (b : ℤ) * (((2 * b + k - degIn G D0 x : ℕ) : ℤ)) * (((degIn G D0 x - b - 1 : ℕ) : ℤ))) =
            ∑ x ∈ F, (b : ℤ) * (2 * (b : ℤ) + (k : ℤ) - (degIn G D0 x : ℤ)) * ((degIn G D0 x : ℤ) - (b : ℤ) - 1) := by
          refine sum_congr rfl fun x hxF => ?_
          have hge : b + 2 ≤ degIn G D0 x := (mem_filter.mp hxF).2
          have hle : degIn G D0 x ≤ 2 * b + k := by have := hDegUH x (mem_filter.mp hxF).1; omega
          have hsub1 : ((2 * b + k - degIn G D0 x : ℕ) : ℤ) = 2 * (b : ℤ) + (k : ℤ) - (degIn G D0 x : ℤ) := by omega
          have hsub2 : ((degIn G D0 x - b - 1 : ℕ) : ℤ) = (degIn G D0 x : ℤ) - (b : ℤ) - 1 := by omega
          rw [hsub1, hsub2]
        rw [hL, hR] at hcast
        exact hcast
      have hStrict := FixedCounting.strict_descent F (fun x => (degIn G D0 x : ℤ)) (b : ℤ) (k : ℤ)
        (by omega) (by omega) hExcess
      linarith

/-- Computable descent loop bounded by the integer potential `potential X0 (degIn G hs.D) b`. -/
def solveDescent_loop (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (hb : 3 ≤ b) (oracle : DivOracle n b) :
    ℕ → HelperState n r → PhaseExit n r × Option FixedSchedule.CallTree
  | 0, hs =>
    match descentStep_fn G (s := s) V A hB hs hb oracle with
    | DescentOut.exit ex ot => (ex, ot)
    | DescentOut.drop hs' => (PhaseExit.equal hs'.c, none)
  | k + 1, hs =>
    match descentStep_fn G (s := s) V A hB hs hb oracle with
    | DescentOut.exit ex ot => (ex, ot)
    | DescentOut.drop hs' => solveDescent_loop V A hB hb oracle k hs'

/-- **Computable Section 9.7 solver (`solveDescent_fn`)**: runs `descentStep_fn` at most
`potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G hs.D) b` times and returns a valid
`PhaseExit` together with the actual executed optional recursive `CallTree`. -/
def solveDescent_fn (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (hs : HelperState n r) (hb : 3 ≤ b) (oracle : DivOracle n b) :
    PhaseExit n r × Option FixedSchedule.CallTree :=
  solveDescent_loop G (s := s) V A hB hb oracle
    (potential (colorClassOn (V \ hs.D) hs.c hs.X) (degIn G hs.D) b) hs

theorem solveDescent_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {hs : HelperState n r} (hval : hs.Valid G V A b s) (hb : 3 ≤ b)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (oracle : DivOracle n b) :
    let res := solveDescent_fn G (s := s) V A hB hs hb oracle
    res.1.Valid G V A s ∧ OracleTreeOk b hs.D.card s res.2 := by
  suffices h : ∀ (P : ℕ) (e : HelperState n r),
      e.Valid G V A b s →
      potential (colorClassOn (V \ e.D) e.c e.X) (degIn G e.D) b ≤ P →
      let res := solveDescent_loop G (s := s) V A hB hb oracle P e
      res.1.Valid G V A s ∧ OracleTreeOk b e.D.card s res.2 from
    h _ hs hval le_rfl
  intro P
  induction P with
  | zero =>
    intro e hve hP0
    have hst := descentStep_fn_spec G (hB := hB) hve hb hd oracle
    unfold solveDescent_loop
    cases hstep : descentStep_fn G (s := s) V A hB e hb oracle with
    | exit ex ot => rw [hstep] at hst; exact hst
    | drop e' => rw [hstep] at hst; omega
  | succ P ih =>
    intro e hve hP
    have hst := descentStep_fn_spec G (hB := hB) hve hb hd oracle
    unfold solveDescent_loop
    cases hstep : descentStep_fn G (s := s) V A hB e hb oracle with
    | exit ex ot => rw [hstep] at hst; exact hst
    | drop e' =>
      rw [hstep] at hst; dsimp only
      obtain ⟨hve', _, hX', _, _, hXeq, hlt⟩ := hst
      have hres := ih e' hve' (by rw [hX', hXeq]; omega)
      have hDeq : e'.D.card = e.D.card := by
        obtain ⟨⟨⟨env, _, _, hD, _⟩⟩, _⟩ := hve
        obtain ⟨⟨⟨env', _, _, hD', _⟩⟩, _⟩ := hve'
        rw [← hD, ← hD', env'.st.dcard, env.st.dcard]
      exact ⟨hres.1, hDeq ▸ hres.2⟩

end KKMS.FixedDescent
