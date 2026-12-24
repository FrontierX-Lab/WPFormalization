import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.CylinderH1TraceTarget
import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.OriginalOuterExtension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Boundary terms for compact smooth tests on the actual product strip. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Function
open scoped Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem hasCompactSupport_cylinder_angular_slice {E : Type*} [Zero E]
    {w : Plane → E} (hS : HasCompactSupport w) (r : ℝ) :
    HasCompactSupport (fun θ : ℝ => w (r, θ)) := by
  have hK : IsCompact (Prod.snd '' tsupport w) := hS.image continuous_snd
  have hsub : support (fun θ : ℝ => w (r, θ)) ⊆ Prod.snd '' tsupport w := by
    intro θ hθ
    exact ⟨(r, θ), subset_tsupport w hθ, rfl⟩
  exact hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsub hK.isClosed)

private theorem cylinderMeasureOnStrip_prod (a b : ℝ) :
    (volume : Measure Plane).restrict (openCylinder a b) =
      (volume.restrict (Ioo a b)).prod volume := by
  rw [show openCylinder a b = Ioo a b ×ˢ (univ : Set ℝ) by ext p; simp [openCylinder],
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem compact_smooth_cylinder_radial_FTC {a b : ℝ} (hab : a ≤ b) (w : Plane → ℂ)
    (hw : ContDiff ℝ 1 w) (hS : HasCompactSupport w) :
    (∫ p in openCylinder a b, cylinderDX w p) = ∫ θ : ℝ, w (b, θ) - w (a, θ) := by
  have hDX : Continuous (cylinderDX w) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hk : HasCompactSupport (cylinderDX w) := hS.fderiv_apply ℝ (1, 0)
  have hI : Integrable (cylinderDX w) ((volume.restrict (Ioo a b)).prod volume) := by
    rw [← cylinderMeasureOnStrip_prod]
    exact (hDX.integrable_of_hasCompactSupport (μ := volume) hk).restrict
  rw [cylinderMeasureOnStrip_prod, integral_prod_symm _ hI]
  apply integral_congr_ae
  filter_upwards with θ
  have hcurve : ContDiff ℝ 1 (fun r : ℝ => w (r, θ)) :=
    hw.comp (contDiff_id.prodMk contDiff_const)
  have hd (r : ℝ) : HasDerivAt (fun r => w (r, θ)) (cylinderDX w (r, θ)) r := by
    rw [cylinderDX, ← original_radial_slice_deriv w hw]
    exact (hcurve.differentiable one_ne_zero r).hasDerivAt
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((hDX.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)

private theorem angular_derivative (w : Plane → ℂ) (hw : ContDiff ℝ 1 w) (r θ : ℝ) :
    HasDerivAt (fun t => w (r, t)) (cylinderDY w (r, θ)) θ := by
  have hp : HasDerivAt (fun t : ℝ => (r, t)) ((0 : ℝ), (1 : ℝ)) θ := by
    exact (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
  exact (hw.differentiable one_ne_zero (r, θ)).hasFDerivAt.comp_hasDerivAt θ hp

private theorem integral_deriv_compact_zero {v : ℝ → ℂ} (hv : ContDiff ℝ 1 v)
    (hS : HasCompactSupport v) : ∫ t : ℝ, deriv v t = 0 := by
  obtain ⟨A, hA⟩ := hS.isBounded.subset_closedBall (0 : ℝ)
  let B := |A| + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hsub : tsupport v ⊆ Ioo (-B) B := by
    intro x hx
    have hb : |x| ≤ A := by simpa [Metric.mem_closedBall, Real.dist_eq] using hA hx
    have hAB : A < B := (le_abs_self A).trans_lt (lt_add_one _)
    exact abs_lt.mp (hb.trans_lt hAB)
  have hzero (x : ℝ) (h : x ∉ Ioo (-B) B) : v x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx => h (hsub hx)
  have hInt : (∫ t in Ioc (-B) B, deriv v t) = ∫ t : ℝ, deriv v t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      deriv_of_notMem_tsupport fun hts => ht (Ioo_subset_Ioc_self (hsub hts))
  rw [← hInt, ← intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hv.differentiable one_ne_zero t).hasDerivAt)
    ((hv.continuous_deriv le_rfl).intervalIntegrable _ _)]
  simp only [hzero B (fun h => lt_irrefl _ h.2), hzero (-B) (fun h => lt_irrefl _ h.1), sub_zero]

theorem compact_smooth_cylinder_angular_FTC (a b : ℝ) (w : Plane → ℂ)
    (hw : ContDiff ℝ 1 w) (hS : HasCompactSupport w) :
    (∫ p in openCylinder a b, cylinderDY w p) = 0 := by
  have hDY : Continuous (cylinderDY w) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hkc : HasCompactSupport (cylinderDY w) := hS.fderiv_apply ℝ (0, 1)
  have hI : Integrable (cylinderDY w) ((volume.restrict (Ioo a b)).prod volume) := by
    rw [← cylinderMeasureOnStrip_prod]
    exact (hDY.integrable_of_hasCompactSupport (μ := volume) hkc).restrict
  rw [cylinderMeasureOnStrip_prod, integral_prod _ hI]
  have hslice (r : ℝ) : (∫ θ : ℝ, cylinderDY w (r, θ)) = 0 := by
    let v (θ : ℝ) := w (r, θ)
    have hv : ContDiff ℝ 1 v := hw.comp (contDiff_const.prodMk contDiff_id)
    have hvc : HasCompactSupport v := hasCompactSupport_cylinder_angular_slice hS r
    simp_rw [← (angular_derivative w hw r _).deriv]
    exact integral_deriv_compact_zero hv hvc
  simp only [hslice, integral_zero]

end WP.V5.Stage1.FermiCollar
