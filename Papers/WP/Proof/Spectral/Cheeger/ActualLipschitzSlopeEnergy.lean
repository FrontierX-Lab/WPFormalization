import Papers.WP.Proof.Geometry.CuspOpeningOldLipschitz
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicWeakSlope
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSlopeMeasurable
import Papers.WP.Proof.Geometry.HyperbolicQuotientSurface

/-! The real Lipschitz tests in the BV relaxation have the actual weak
energy, with the original hyperbolic metric and area. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter MeasureTheory WP.Analysis.MetricRelaxation
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.CuspOpening
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hf : OrbitSurface.area Γ univ ≠ ⊤)

include hf in
/-- On the complete actual quotient, the squared metric slope of a real
Lipschitz function is exactly its distributional weak energy. -/
theorem actual_lintegral_localSlope_sq_eq_weakEnergy
    {f : OrbitSurface Γ → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f) :
    (∫⁻ x, localSlope f x ^ (2 : ℕ) ∂OrbitSurface.area Γ) =
      weakEnergy Γ (fun x => (f x : ℂ)) := by
  let F := originalRealLift Γ f
  let S := ActualSurface.quotientSurface Γ hf
  let gx := fun p : Plane => ((lineDeriv ℝ F p (1, 0) : ℝ) : ℂ)
  let gy := fun p : Plane => ((lineDeriv ℝ F p (0, 1) : ℝ) : ℂ)
  have hweak : IsWeakGradient Γ (fun x => (f x : ℂ)) gx gy :=
    old_opening_plane_lift_weak_gradient Γ hLip
  rw [weakEnergy_eq_gradientEnergy Γ hweak]
  have hpres : MeasurePreserving (OrbitSurface.projection Γ)
      (volume.restrict (OrbitSurface.fundamentalDomain Γ)) (OrbitSurface.area Γ) :=
    ⟨(OrbitSurface.continuous_projection Γ).measurable, rfl⟩
  have hmeas : Measurable (fun x => localSlope f x ^ (2 : ℕ)) :=
    (measurable_localSlope_of_continuous f hLip.continuous).pow_const 2
  rw [← hpres.lintegral_comp hmeas]
  unfold gradientEnergy
  have hd := upperHalfPlane_ae_of_plane_ae (old_opening_plane_lift_ae_differentiableAt Γ hLip)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hd] with z hz
  have hzP : (z.re, z.im) ∈ upperPlane := z.im_pos
  have hF : DifferentiableAt ℝ F (z.re, z.im) := hz hzP
  let D := fderiv ℝ F (z.re, z.im)
  let L := D.comp Complex.equivRealProdCLM.toContinuousLinearMap
  let G := F ∘ Complex.equivRealProdCLM
  have hG : HasFDerivAt G L (z : ℂ) :=
    hF.hasFDerivAt.comp (z : ℂ) Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt
  have hcenter : z ∈ interior S.domain := by
    change z ∈ interior (univ : Set ℍ)
    simp
  have hlocal : ∀ᶠ y : ℍ in 𝓝 z, G (y : ℂ) = f (S.project y) :=
    Eventually.of_forall (old_opening_plane_lift_projection Γ f)
  have hslope := quotient_interior_localSlope_eq_differential S hcenter f hG hlocal
  change localSlope f (OrbitSurface.projection Γ z) = _ at hslope
  rw [hslope, ← ENNReal.ofReal_pow (by positivity), mul_pow, complex_real_differential_norm_sq]
  have hOne : L 1 = lineDeriv ℝ F (z.re, z.im) (1, 0) := by
    rw [hF.lineDeriv_eq_fderiv]
    simp [L, D, Complex.equivRealProdCLM_apply]
  have hI : L Complex.I = lineDeriv ℝ F (z.re, z.im) (0, 1) := by
    rw [hF.lineDeriv_eq_fderiv]
    simp [L, D, Complex.equivRealProdCLM_apply]
  simp only [gx, gy, Complex.norm_real, Real.norm_eq_abs, sq_abs, hOne, hI]

include hf in
/-- In finite area a globally Lipschitz real function has finite weak energy,
without any auxiliary choice of its gradient or spectral representative. -/
theorem actual_weakEnergy_lt_top_of_lipschitz
    {f : OrbitSurface Γ → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f) :
    weakEnergy Γ (fun x => (f x : ℂ)) < ⊤ := by
  rw [← actual_lintegral_localSlope_sq_eq_weakEnergy Γ hf hLip]
  have hs (x : OrbitSurface Γ) : localSlope f x ≤ (K : ℝ≥0∞) := by
    unfold localSlope
    refine (iInf_le _ ⟨1, zero_lt_one⟩).trans (iSup_le fun y => ?_)
    have hle := hLip.dist_le_mul y.val x
    rw [Real.dist_eq] at hle
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (dist_pos.mpr y.property.1)).mpr hle)
  calc
    _ ≤ ∫⁻ x : OrbitSurface Γ, (K : ℝ≥0∞) ^ (2 : ℕ) ∂OrbitSurface.area Γ :=
      lintegral_mono fun x => pow_le_pow_left' (hs x) 2
    _ < ⊤ := by
      rw [lintegral_const]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hf)

end WP.Spectral.RelativeGeodesic
