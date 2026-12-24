import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal MeasureTheory

namespace WP.Geometry.Classical

/-- The literal compact-test divergence is globally integrable. -/
theorem integrable_compactTest_divergence (F : ℂ → ℂ)
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    Integrable (fun z : ℂ => (fderiv ℝ F z 1).re + (fderiv ℝ F z Complex.I).im) := by
  let D : ℂ → ℝ := fun z => (fderiv ℝ F z 1).re + (fderiv ℝ F z Complex.I).im
  have hDeriv (v : ℂ) : Continuous (fun z => fderiv ℝ F z v) :=
    (hF.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)
  have hD : Continuous D :=
    (Complex.continuous_re.comp (hDeriv 1)).add (Complex.continuous_im.comp (hDeriv Complex.I))
  have hSub : tsupport D ⊆ tsupport F := by
    apply closure_minimal ?_ (isClosed_tsupport F)
    intro z hz
    by_contra hn
    apply hz
    simp [D, fderiv_of_notMem_tsupport ℝ hn]
  exact hD.integrable_of_hasCompactSupport
    (hFc.of_isClosed_subset (isClosed_tsupport D) hSub)

/-- The second integrability conclusion of the exact Gauss–Green leaf uses
local frontier length only on the actual support. -/
theorem integrableOn_frontier_compactTest_norm {V : Type*} [NormedAddCommGroup V] (E : Set ℂ)
    (hfront : ∀ K : Set ℂ, IsCompact K →
      (μH[1] : Measure ℂ) (frontier E ∩ K) ≠ ∞)
    (F : ℂ → V) (hF : Continuous F) (hFc : HasCompactSupport F) :
    IntegrableOn (fun z : ℂ => ‖F z‖) (frontier E) (μH[1] : Measure ℂ) := by
  let ν := (μH[1] : Measure ℂ).restrict (frontier E ∩ tsupport F)
  letI : IsFiniteMeasure ν := ⟨by
    change (μH[1] : Measure ℂ).restrict (frontier E ∩ tsupport F) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (hfront _ hFc)⟩
  have hN : Integrable (fun z => ‖F z‖) ν :=
    hF.norm.integrable_of_hasCompactSupport hFc.norm
  have hSupport : Function.support (fun z => ‖F z‖) ⊆ tsupport F := by
    intro z hz
    apply subset_tsupport F
    intro hzZero
    exact hz (by simp [hzZero])
  apply (integrableOn_iff_integrable_of_support_subset hSupport).mp
  unfold IntegrableOn
  rw [Measure.restrict_restrict (isClosed_tsupport F).measurableSet, inter_comm]
  exact hN

end WP.Geometry.Classical
