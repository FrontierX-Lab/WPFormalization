import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDisplayFormula
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeHessian
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreFlatLog

/-! A compact change of the regularization has zero Green pairing with a local unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {w f c : ℂ → ℝ}

theorem green_sym (hg : Test f) (hc : Test c) :
    (∫ z, f z * dd c z) = ∫ z, c z * dd f z := by
  rw [dd,dd,dot_green hg hc.smooth,dot_green hc hg.smooth]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold dot
  ring

theorem correction_zero (hw : Test w) (hf : ContDiff ℝ ∞ f) (hc : Test c)
    (he : ∀ z, c z ≠ 0 → w =ᶠ[𝓝 z] 1 ∧ HarmonicAt f z) :
    (∫ z, w z * (f z * dd c z)) = 0 := by
  have ht : Test (w * f) := ⟨hw.smooth.mul hf,hw.compact.mul_right⟩
  simp_rw [← mul_assoc]
  change (∫ z, (w * f) z * dd c z) = 0
  rw [green_sym ht hc]
  have hz : (fun z => c z * dd (w * f) z) = 0 := by
    funext z
    by_cases h : c z = 0
    · rw [h, zero_mul,Pi.zero_apply]
    have hk : w * f =ᶠ[𝓝 z] f := by
      filter_upwards [(he z h).1] with y hy
      rw [Pi.mul_apply, show w y = 1 from hy, one_mul]
    have h₁ : dd (w * f) z = dd f z := Relative.congr Radial.J hk _ _
    rw [h₁,harmonic hf (he z h).2,mul_zero,Pi.zero_apply]
  rw [hz]
  exact integral_zero _ _

theorem correction_log (hw : Test w) (hf : ContDiff ℝ ∞ f) (hc : Test c)
    (he : ∀ z, c z ≠ 0 → w =ᶠ[𝓝 z] 1 ∧
      ∃ v : ℂ → ℂ, AnalyticAt ℂ v z ∧ v z ≠ 0 ∧
        ∀ᶠ y in 𝓝 z, f y = Real.log (Complex.normSq (v y))) :
    (∫ z, w z * (f z * dd c z)) = 0 := by
  apply correction_zero hw hf hc
  intro z hz
  obtain ⟨hw',v,hv,hn,he'⟩ := he z hz
  exact ⟨hw',Relative.log_unit hv hn he'⟩

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
