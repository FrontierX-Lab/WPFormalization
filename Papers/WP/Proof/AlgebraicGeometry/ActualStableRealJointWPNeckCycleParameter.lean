import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Local periods suffice for continuity of the averaged correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


theorem correction_period {H : ℝ → ℂ} {k c : ℝ} (hc : Continuous H)
    (hk : 0 < k) (hp : ∀ a, H (a + k) = H a + (k : ℂ) * Ω) (h : 0 < c)
    (he : Periodic (Complex.exp ∘ H) c) : correction H k = correction H c := by
  have d := drift_congr (hc.comp (continuous_id.add continuous_const)) hc he
  change drift (fun s => H (s+c)) = drift H at d
  have hd := correction_shift hc hk hp c
  unfold correction at hd
  rw [d] at hd
  apply mean_unique (continuous_drift hc) hk h (periodic_drift hp)
  intro a
  have hh := congrFun d a
  simp only [drift,Complex.sub_im,zero_add,sub_div] at hh hd ⊢
  linarith

theorem continuous_correction_choice {Z : Type} [TopologicalSpace Z] (H : Z → ℝ → ℂ)
    (h : ∀ z, Continuous (H z))
    (he : Continuous (fun p : Z × ℝ => Complex.exp (H p.1 p.2)))
    (k : Z → ℝ) (hk : ∀ z, 0 < k z)
    (hp : ∀ z a, H z (a + k z) = H z a + (k z : ℂ) * Ω)
    (hl : ∀ z : Z, ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 z, Periodic (Complex.exp ∘ H y) c) :
    Continuous (fun z => correction (H z) (k z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨c, hc, hc'⟩ := hl z
  exact (continuous_correction H h he c).continuousAt.congr_of_eventuallyEq
    (hc'.mono fun y hy => correction_period (h y) (hk y) (hp y) hc hy)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
