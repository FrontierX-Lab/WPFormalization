import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeNearScreenTransfer

/-! Passing to the unscreened cap mean with uniformly small original
prelimit omission and monotone exhaustion of the original limiting law. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped ENNReal Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

/-- Individual screened means converge, and a small discarded prelimit
mean can be reached along the nested screens. The unscreened prelimit
means converge to the supremum of the limiting screened means. -/
theorem tendsto_cap_mean_of_vanishing_screen_omission
    (U : ℕ → ℝ≥0∞) (M : ℕ → ℕ → ℝ≥0∞) (L : ℕ → ℝ≥0∞)
    (hLim : ∀ i, Tendsto (M i) atTop (𝓝 (L i)))
    (hLower : ∀ i, ∀ᶠ m in atTop, M i m ≤ U m)
    (hUpper : ∀ ε : ℝ≥0∞, 0 < ε → ∃ i, ∀ᶠ m in atTop, U m ≤ M i m + ε) :
    Tendsto U atTop (𝓝 (⨆ i, L i)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨i,hi⟩ := lt_iSup_iff.mp ha
    filter_upwards [(tendsto_order.mp (hLim i)).1 a hi,hLower i] with m hm hL
    exact hm.trans_le hL
  · intro b hb
    obtain ⟨s,hs,hsb⟩ := exists_between hb
    obtain ⟨t,hst,htb⟩ := exists_between hsb
    let ε := t-s
    have hε : 0 < ε := tsub_pos_of_lt hst
    obtain ⟨i,hi⟩ := hUpper ε hε
    have hL : L i < s := (le_iSup L i).trans_lt hs
    filter_upwards [(tendsto_order.mp (hLim i)).2 s hL,hi] with m hm hU
    calc
      U m ≤ M i m + ε := hU
      _ ≤ s + ε := add_le_add_left hm.le ε
      _ = t := add_tsub_cancel_of_le hst.le
      _ < b := htb

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
