import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspGreenOff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspGradientControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreLogarithmicArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafWeightTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionIntegral

/-! Local analytic estimates for the logarithm of a meromorphic cotangent form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open Physical.Liouville Physical.Liouville.Puncture Physical.Boundary
open Physical.Holonomy.Goldman.Periods.Filling
open Plane

namespace Surface.Genus
variable {f g w : ℂ → ℝ} {z : ℂ} {r : ℝ}

theorem liouville {b : ℂ → ℂ}
    (h : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ b w ∧ deriv b w ≠ 0 ∧
      PullMetric (f w) b w ∧ f w = branchLog b w) :
    ContDiffAt ℝ ∞ f z ∧ Δ f z = 4 * Real.exp (f z) := by
  have hg : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y := by
    filter_upwards [h.eventually_nhds] with y hy
    obtain ⟨hs, hd, hp, _⟩ := hy.self_of_nhds
    have h₁ : ContDiffAt ℝ ∞ (Complex.imCLM ∘ b) y :=
      Complex.imCLM.contDiff.contDiffAt.comp _ (hs.contDiffAt.restrict_scalars ℝ)
    have hn : 2 * (b y).im ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hp.1.ne')
    have h₂ : ContDiffAt ℝ ∞ (branchLog b) y :=
      ((Drop.norm_square hs.deriv).div (contDiffAt_const.mul (h₁.pow 2)) hn).log
        (div_ne_zero (Complex.normSq_pos.mpr hd).ne' hn)
    exact h₂.congr_of_eventuallyEq (hy.mono fun _ hh => hh.2.2.2)
  refine ⟨hg.self_of_nhds, ?_⟩
  let p := ((0 : Model 0), z)
  have ht : Tendsto Prod.snd (𝓝 p) (𝓝 z) := continuous_snd.tendsto p
  have hj : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (f ∘ Prod.snd) y :=
    (ht.eventually hg).mono fun y hy => hy.comp y contDiffAt_snd
  obtain ⟨a, ha, he⟩ := extend_germ hj
  have hh : HalfPlaneMetric a p := by
    refine ⟨b ∘ Prod.snd, ?_⟩
    filter_upwards [ht.eventually h, he] with y hy e
    rw [e]
    exact ⟨(hy.1.contDiffAt.restrict_scalars ℝ).comp _ contDiffAt_snd, hy.2.2.1⟩
  have hl := vertical_area ha hh
  rw [hessian_opposite] at hl
  erw [← Relative.restrict_hessian (0 : Model 0) (Hermitian.J 0) ha z] at hl
  have hm : Relative.restrict (0 : Model 0) a =ᶠ[𝓝 z] f :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
  erw [Relative.congr Radial.J hm, he.eq_of_nhds] at hl
  change -dd f z = Real.exp (f z) / π at hl
  rw [← plane_lap hg.self_of_nhds, neg_mul, ← mul_neg, hl]
  field_simp

end Surface.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
