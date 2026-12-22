module

public import KKMS.Spec
public import KKOre.Main

@[expose] public section

/-! The companion theorem is declared in namespace KKOre in module KKOre.Main.
The only change in the exceptional graph parameters is the strict upper endpoint. -/

namespace KKMS

open SimpleGraph

theorem admissible_equitable.{u} {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : 3 ≤ r) (h : IsAdmissible G r) : KKMS.EquitablyColorable G r := by
  apply KKOre.kierstead_kostochka_ore.{u} G hr h.1
  · exact fun C e => h.2 C (Or.inl e)
  · intro C j hj hpos hle e
    exact h.2 C (Or.inr ⟨j, hj, hpos, by omega, e⟩)

end KKMS
