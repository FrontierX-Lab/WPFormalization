import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFluxCoordinateChange
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFiniteFluxChartWeights

/-! The derivative-of-weight part of the localized Stokes identity is an
actual quotient scalar, and the finite family of these terms cancels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
open Function MeasureTheory Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

/-- The two mixed area coefficients define one continuous linear
functional at an original spatial point after integration in time. -/
theorem integrated_poincare_flux_is_continuous_linear
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hPos : ∀ p, y p ≠ 0) (p : ℝ × ℝ) :
    ∃ β : (ℝ × ℝ) →L[ℝ] ℝ, ∀ v, β v = integratedPoincareFlux x y v p := by
  let i := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  let X (t : ℝ) := fderiv ℝ x (t,p)
  let Y (t : ℝ) := fderiv ℝ y (t,p)
  let a : ℝ × (ℝ × ℝ) := (1,0)
  let b (t : ℝ) := (1 / y (t,p)^2) •
    ((X t a) • (Y t).comp i - (Y t a) • (X t).comp i)
  have hI : Continuous (fun t : ℝ => (t,p)) := continuous_id.prodMk continuous_const
  have hX : Continuous X := (hx.continuous_fderiv one_ne_zero).comp hI
  have hY : Continuous Y := (hy.continuous_fderiv one_ne_zero).comp hI
  have hScalar : Continuous (fun t : ℝ => 1 / y (t,p)^2) :=
    continuous_const.div ((hy.continuous.comp hI).pow 2) (fun t => pow_ne_zero 2 (hPos _))
  have hb : Continuous b := hScalar.smul
    (((hX.clm_apply continuous_const).smul (hY.clm_comp continuous_const)).sub
      ((hY.clm_apply continuous_const).smul (hX.clm_comp continuous_const)))
  refine ⟨∫ t in (0 : ℝ)..1, b t,fun v => ?_⟩
  rw [ContinuousLinearMap.intervalIntegral_apply (hb.intervalIntegrable 0 1)]
  unfold integratedPoincareFlux
  apply intervalIntegral.integral_congr
  intro t _
  change (1 / y (t,p)^2) * (X t a * Y t (0,v) - Y t a * X t (0,v)) =
    (X t a * Y t (0,v) - X t (0,v) * Y t a) / y (t,p)^2
  ring

/-- This is the intrinsic scalar multiplying the actual area when the
partition weight is differentiated in the local Stokes identity. -/
def originalFluxWeightRemainder
    (W : ℝ × ℝ → ℝ) (x y : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  (fderiv ℝ W p (1,0) * integratedPoincareFlux x y (0,1) p -
    fderiv ℝ W p (0,1) * integratedPoincareFlux x y (1,0) p) / originalLogHeightAreaDensity p

theorem continuous_originalFluxWeightRemainder
    (W : ℝ × ℝ → ℝ) (hW : ContDiff ℝ 1 W)
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hPos : ∀ p, y p ≠ 0) : Continuous (originalFluxWeightRemainder W x y) := by
  obtain ⟨hFlux,_⟩ := integrated_poincare_flux_area_change x y hx hy hPos
  have hD (v : ℝ × ℝ) : Continuous (fun p => fderiv ℝ W p v) :=
    (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hρ : Continuous originalLogHeightAreaDensity := by
    rw [show originalLogHeightAreaDensity = fun p => Real.exp (-p.2) from
      funext originalLogHeightAreaDensity_eq_exp]
    exact Real.continuous_exp.comp continuous_snd.neg
  exact (((hD (1,0)).mul (hFlux (0,1)).continuous).sub
    ((hD (0,1)).mul (hFlux (1,0)).continuous)).div hρ
      (fun p => by rw [originalLogHeightAreaDensity_eq_exp]; exact Real.exp_ne_zero _)

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual derivative-of-weight scalar is unchanged on overlapping
deck sheets. It is computed from the original quotient weight. -/
theorem originalFluxWeightRemainder_actual_deck_invariant
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hDeck : ∀ (a : Γ) t z, L (t,originalLogHeightChart (a • z)) =
      a • L (t,originalLogHeightChart z))
    (W : ℝ × ℝ → ℝ) (hW : Differentiable ℝ W)
    (a : Γ) (hWdeck : ∀ p, W (originalLogHeightFrame (a : SL(2, ℝ)) p) = W p)
    (p : ℝ × ℝ) :
    let M := originalLogHeightFrame (a : SL(2, ℝ))
    let x (z : ℝ × (ℝ × ℝ)) := (L z).re
    let y (z : ℝ × (ℝ × ℝ)) := (L z).im
    originalFluxWeightRemainder W x y (M p) = originalFluxWeightRemainder W x y p := by
  let M := originalLogHeightFrame (a : SL(2, ℝ))
  let x (z : ℝ × (ℝ × ℝ)) := (L z).re
  let y (z : ℝ × (ℝ × ℝ)) := (L z).im
  let A := fderiv ℝ M p
  let ρ := originalLogHeightAreaDensity
  have hx : ContDiff ℝ 1 x := (Complex.reCLM.contDiff.comp hL).of_le (by simp)
  have hy : ContDiff ℝ 1 y := (Complex.imCLM.contDiff.comp hL).of_le (by simp)
  obtain ⟨B,hB⟩ := integrated_poincare_flux_is_continuous_linear x y hx hy (fun z => (L z).im_ne_zero) p
  obtain ⟨B',hB'⟩ := integrated_poincare_flux_is_continuous_linear x y hx hy (fun z => (L z).im_ne_zero) (M p)
  let D := (fderiv ℝ W p).prod B
  let D' := (fderiv ℝ W (M p)).prod B'
  have hEq (v : ℝ × ℝ) : D' (A v) = D v := by
    apply Prod.ext
    · change fderiv ℝ W (M p) (A v) = fderiv ℝ W p v
      have hDer := (hW (M p)).hasFDerivAt.comp p
        ((contDiff_originalLogHeightFrame (a : SL(2, ℝ))).differentiable (by simp) p).hasFDerivAt
      have hW' : W ∘ M = W := funext hWdeck
      rw [hW'] at hDer
      exact congrArg (fun z : (ℝ × ℝ) →L[ℝ] ℝ => z v) hDer.fderiv.symm
    · change B' (A v) = B v
      rw [hB',hB]
      exact integrated_poincare_flux_actual_deck_covariance L hL hDeck a p v
  have hD : D'.comp A = D := ContinuousLinearMap.ext hEq
  have hDet := LinearMap.det_comp D'.toLinearMap A.toLinearMap
  change (D'.comp A).det = D'.det * A.det at hDet
  rw [hD] at hDet
  have hρ := originalLogHeightAreaDensity_frame (a : SL(2, ℝ)) p
  change A.det * ρ (M p) = ρ p at hρ
  have hρPos (p : ℝ × ℝ) : 0 < ρ p := by
    change 0 < originalLogHeightAreaDensity p
    rw [originalLogHeightAreaDensity_eq_exp]
    exact Real.exp_pos _
  have hA : A.det ≠ 0 := by
    intro h
    rw [h,zero_mul] at hρ
    exact (hρPos p).ne' hρ.symm
  have hScalar : D'.det / ρ (M p) = D.det / ρ p := by
    rw [hDet,← hρ]
    field_simp [hA,(hρPos (M p)).ne']
  rw [original_realPair_det D',original_realPair_det D] at hScalar
  change (fderiv ℝ W (M p) (1,0) * B' (0,1) - fderiv ℝ W (M p) (0,1) * B' (1,0)) /
      ρ (M p) = (fderiv ℝ W p (1,0) * B (0,1) - fderiv ℝ W p (0,1) * B (1,0)) / ρ p at hScalar
  simp only [hB,hB'] at hScalar
  exact hScalar

/-- The sum of the lifted remainder scalars vanishes under the exact
finite partition on the physical support of the original motion. -/
theorem originalFluxWeightRemainder_finite_sum_zero
    {ι : Type*} [Fintype ι] (W : ι → ℝ × ℝ → ℝ)
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (K : Set (ℝ × ℝ)) (hDiff : ∀ i, Differentiable ℝ (W i))
    (hUnity : ∀ p ∈ K, (fun w => ∑ i : ι, W i w) =ᶠ[𝓝 p] fun _ => 1)
    (hOutside : ∀ p ∉ K, ∀ t, x (t,p) = x (0,p) ∧ y (t,p) = y (0,p))
    (p : ℝ × ℝ) : ∑ i : ι, originalFluxWeightRemainder (W i) x y p = 0 := by
  have hVan (w : ℝ × ℝ) (hw : w ∉ K) (v : ℝ × ℝ) : integratedPoincareFlux x y v w = 0 :=
    integrated_poincare_flux_eq_zero_of_stationary x y hx hy w v
      (fun t => (hOutside w hw t).1) (fun t => (hOutside w hw t).2)
  simp only [originalFluxWeightRemainder,← Finset.sum_div]
  rw [flux_partition_weight_derivatives_cancel W (1,0) (0,1)
    (integratedPoincareFlux x y (1,0)) (integratedPoincareFlux x y (0,1))
    K (fun i => hDiff i) hUnity (fun w hw => ⟨hVan w hw _,hVan w hw _⟩) p,zero_div]

end WP.Spectral.RelativeGeodesic
