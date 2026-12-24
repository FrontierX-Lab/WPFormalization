import Papers.WP.Proof.Geometry.CuspOpeningLipschitzTileEnergy

/-! A quantitative weak energy density estimate for the genuine degree-one
distance cutoff. Localizing the existing quotient lift avoids a global
Euclidean Lipschitz assumption in the half-plane. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.CuspOpening

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]

/-- An original quotient one-Lipschitz trial has physical gradient
density at most ten almost everywhere. The numerical slack is sufficient
for the short-waist odd-sector Rayleigh bound. -/
theorem cutoff_openingLineEnergyDensity_le_ten {f : OrbitSurface Γ → ℝ}
    (hf : LipschitzWith 1 f) :
    ∀ᵐ z : ℍ ∂volume, openingLineEnergyDensity (originalRealLift Γ f) z ≤ 10 := by
  let F := originalRealLift Γ f
  have hDiff := upperHalfPlane_ae_of_plane_ae (old_opening_plane_lift_ae_differentiableAt Γ hf)
  filter_upwards [hDiff] with z hz
  let p : Plane := (z.re, z.im)
  let a : ℝ := (9 / 10) * z.im
  have ha : 0 < a := by positivity
  have hlt : a < z.im := by dsimp [a]; linarith [z.im_pos]
  have hN : {q : Plane | a ≤ q.2} ∈ 𝓝 p :=
    mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds hlt)
      (fun _ h => (show a < _ from h).le)
  have hBd : ‖fderiv ℝ F p‖ ≤ (20 / 9) / z.im := by
    have h := norm_fderiv_le_of_lipschitzOn ℝ hN
      (old_opening_plane_lift_lipschitzOn_above_bound Γ hf ha)
    refine h.trans_eq ?_
    change 2 * (1 : ℝ) / a = (20 / 9) / z.im
    dsimp [a]
    field_simp [z.im_pos.ne']
    norm_num
  have hD (v : Plane) (hv : ‖v‖ = 1) :
      ‖((lineDeriv ℝ F p v : ℝ) : ℂ)‖ ≤ (20 / 9) / z.im := by
    rw [Complex.norm_real, (hz z.im_pos).lineDeriv_eq_fderiv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by rwa [hv, mul_one])
  have h1 := hD (1,0) (by simp)
  have h2 := hD (0,1) (by simp)
  have h : z.im ^ 2 * (‖((lineDeriv ℝ F p (1,0) : ℝ) : ℂ)‖ ^ 2 +
        ‖((lineDeriv ℝ F p (0,1) : ℝ) : ℂ)‖ ^ 2) ≤ 10 := by
    calc
      _ ≤ z.im ^ 2 * (((20 / 9) / z.im) ^ 2 + ((20 / 9) / z.im) ^ 2) := by gcongr
      _ = 2 * (20 / 9 : ℝ) ^ 2 := by field_simp [z.im_pos.ne']; ring
      _ ≤ 10 := by norm_num
  simpa only [openingLineEnergyDensity, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h

/-- The weaker numerical cutoff bound used by the two-copy trial. -/
theorem cutoff_openingLineEnergyDensity_le {f : OrbitSurface Γ → ℝ}
    (hf : LipschitzWith 1 f) :
    ∀ᵐ z : ℍ ∂volume, openingLineEnergyDensity (originalRealLift Γ f) z ≤ 18 := by
  filter_upwards [cutoff_openingLineEnergyDensity_le_ten Γ hf] with z hz
  exact hz.trans (by norm_num)

/-- The physical form energy of a one-Lipschitz trial is bounded by
the area of its actual varying region times the same numerical bound. -/
theorem actual_one_lipschitz_cutoff_weakEnergy_le_ten [IsCancelSMul Γ ℍ]
    {f : OrbitSurface Γ → ℝ} (hf : LipschitzWith 1 f)
    (U : Set (OrbitSurface Γ)) (hU : MeasurableSet U)
    (hFlat : ∀ z : ℍ, OrbitSurface.projection Γ z ∉ U →
      originalRealLift Γ f =ᶠ[𝓝 (z.re, z.im)] fun _ => f (OrbitSurface.projection Γ z)) :
    weakEnergy Γ (fun q => (f q : ℂ)) ≤ 10 * OrbitSurface.area Γ U := by
  let D := OrbitSurface.fundamentalDomain Γ
  let A := OrbitSurface.projection Γ ⁻¹' U
  have hA : MeasurableSet A := OrbitSurface.measurable_projection Γ hU
  rw [weakEnergy_eq_gradientEnergy Γ (old_opening_plane_lift_weak_gradient Γ hf)]
  change (∫⁻ z in D, openingLineEnergyDensity (originalRealLift Γ f) z) ≤ _
  calc
    _ ≤ ∫⁻ z in D, A.indicator (fun _ => (10 : ℝ≥0∞)) z := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (cutoff_openingLineEnergyDensity_le_ten Γ hf)] with z hz
      by_cases h : z ∈ A
      · simpa only [indicator_of_mem h] using hz
      · have hz0 (v : Plane) :
            lineDeriv ℝ (originalRealLift Γ f) (z.re,z.im) v = 0 := by
          rw [(hFlat z h).lineDeriv_eq]
          simp [lineDeriv]
        simp [openingLineEnergyDensity, hz0, indicator_of_notMem h]
    _ = _ := by
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ,
        Measure.restrict_apply hA, OrbitSurface.area_apply Γ hU]

/-- The two-copy estimate with the numerical coefficient used above. -/
theorem actual_one_lipschitz_cutoff_weakEnergy_le [IsCancelSMul Γ ℍ]
    {f : OrbitSurface Γ → ℝ} (hf : LipschitzWith 1 f)
    (U : Set (OrbitSurface Γ)) (hU : MeasurableSet U)
    (hFlat : ∀ z : ℍ, OrbitSurface.projection Γ z ∉ U →
      originalRealLift Γ f =ᶠ[𝓝 (z.re, z.im)] fun _ => f (OrbitSurface.projection Γ z)) :
    weakEnergy Γ (fun q => (f q : ℂ)) ≤ 18 * OrbitSurface.area Γ U :=
  (actual_one_lipschitz_cutoff_weakEnergy_le_ten Γ hf U hU hFlat).trans
    (mul_le_mul' (by norm_num) le_rfl)

end WP.V5.Spectral.ShortPantsResidual
