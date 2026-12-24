import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAmbientJacobian
import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.HyperbolicDensity

/-! The physical Jacobian of the actual lifted isotopy computes the
actual quotient area on every injective original coordinate patch. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter Function MeasureTheory Set
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.MovingArea

namespace WP.Spectral.RelativeGeodesic

private theorem spatial_poincare_density_eq_det
    (x y : ℝ × (ℝ × ℝ) → ℝ) (t : ℝ) (p : ℝ × ℝ)
    (hx : DifferentiableAt ℝ x (t,p)) (hy : DifferentiableAt ℝ y (t,p)) :
    poincarePullbackDensity x y (0,(1,0)) (0,(0,1)) (t,p) =
      (fderiv ℝ (fun q : ℝ × ℝ => (x (t,q),y (t,q))) p).det / y (t,p)^2 := by
  let i := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hI : HasFDerivAt (fun q : ℝ × ℝ => (t,q)) i p :=
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
  have hF := (hx.hasFDerivAt.prodMk hy.hasFDerivAt).comp p hI
  change HasFDerivAt (fun q => (x (t,q),y (t,q))) _ p at hF
  rw [hF.fderiv,original_realPair_det]
  rfl

private theorem measurable_actual_lift_patch (L : C(ℝ × (ℝ × ℝ),ℍ))
    (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (t : ℝ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hInj : Injective (fun q => ((L (t,q)).re,(L (t,q)).im))) :
    MeasurableSet ((fun q => L (t,q)) '' S) := by
  let Φ (q : ℝ × ℝ) := ((L (t,q)).re,(L (t,q)).im)
  let E : ℍ → ℝ × ℝ := fun z => (z.re,z.im)
  have hE : MeasurableEmbedding E :=
    Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe
  have hΦ : ContDiff ℝ ∞ Φ := Complex.equivRealProdCLM.contDiff.comp
    (hL.comp (contDiff_const.prodMk contDiff_id))
  have hImg : E '' ((fun q => L (t,q)) '' S) = Φ '' S := image_image E _ S
  apply hE.measurableSet_image.mp
  rw [hImg]
  exact measurable_image_of_fderivWithin hS
    (fun p _ => (hΦ.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt) hInj.injOn

/-- The actual area on the lifted patch has the oriented Poincaré
density. The positive Jacobian removes the absolute value in physical
change of variables. -/
theorem integral_actual_lifted_ambient_area
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (t : ℝ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hInj : Injective (fun q => ((L (t,q)).re,(L (t,q)).im)))
    (hPos : ∀ p, 0 < (fderiv ℝ (fun q : ℝ × ℝ => ((L (t,q)).re,(L (t,q)).im)) p).det)
    (g : ℍ → ℝ) :
    let x (z : ℝ × (ℝ × ℝ)) := (L z).re
    let y (z : ℝ × (ℝ × ℝ)) := (L z).im
    (∫ z in (fun q => L (t,q)) '' S, g z ∂(volume : Measure ℍ)) =
      ∫ p in S, poincarePullbackDensity x y (0,(1,0)) (0,(0,1)) (t,p) * g (L (t,p)) := by
  let χ := Complex.equivRealProdCLM
  let Φ (q : ℝ × ℝ) := ((L (t,q)).re,(L (t,q)).im)
  let F (q : ℂ) := euclideanDensity q • g (UpperHalfPlane.ofComplex q)
  let T : Set ℍ := (fun q => L (t,q)) '' S
  have hT := measurable_actual_lift_patch L hL t S hS hInj
  have hΦ : ContDiff ℝ ∞ Φ := χ.contDiff.comp (hL.comp (contDiff_const.prodMk contDiff_id))
  have hComplex : χ.symm ⁻¹' ((↑) '' T : Set ℂ) = Φ '' S := by
    ext p
    change χ.symm p ∈ ((↑) '' T : Set ℂ) ↔ p ∈ Φ '' S
    simp only [T,image_image]
    constructor
    · rintro ⟨q,hq,hqP⟩
      refine ⟨q,hq,?_⟩
      change χ (L (t,q) : ℂ) = p
      simpa only [χ.apply_symm_apply] using congrArg χ hqP
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q,hq,by exact (χ.symm_apply_apply (L (t,q) : ℂ)).symm⟩
  have hMoving := integral_hyperbolic_eq_complex T hT g
  change (∫ z in T, g z) = ∫ z in ((↑) '' T : Set ℂ), F z at hMoving
  have hPlane :
      (∫ z in ((↑) '' T : Set ℂ), F z) = ∫ p in Φ '' S, F (χ.symm p) := by
    rw [← hComplex]
    exact (Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding F ((↑) '' T)).symm
  change (∫ z in T, g z) = _
  rw [hMoving,hPlane]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun p _ => (hΦ.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt) hInj.injOn]
  apply setIntegral_congr_fun hS
  intro p _
  have hx := (Complex.reCLM.contDiff.comp hL).differentiable (by simp) (t,p)
  have hy := (Complex.imCLM.contDiff.comp hL).differentiable (by simp) (t,p)
  change DifferentiableAt ℝ (fun z => (L z).re) (t,p) at hx
  change DifferentiableAt ℝ (fun z => (L z).im) (t,p) at hy
  change _ = poincarePullbackDensity (fun z => (L z).re) (fun z => (L z).im)
    (0,(1,0)) (0,(0,1)) (t,p) * g (L (t,p))
  rw [spatial_poincare_density_eq_det _ _ t p hx hy]
  change |(fderiv ℝ Φ p).det| * F (χ.symm (Φ p)) =
    (fderiv ℝ Φ p).det / (L (t,p)).im^2 * g (L (t,p))
  rw [abs_of_pos (hPos p)]
  change (fderiv ℝ Φ p).det * F (χ.symm (χ (L (t,p) : ℂ))) = _
  rw [χ.symm_apply_apply]
  simp only [F,euclideanDensity,UpperHalfPlane.ofComplex_apply,smul_eq_mul,one_mul,div_mul_eq_mul_div]
  change _ * (g (L (t,p)) / (L (t,p)).im^2) = _
  rw [mul_div_assoc]

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- On an injective chart of the original quotient, the moved area
integral is exactly the upstairs signed-density integral in the
original coordinates, with the actual moved observation. -/
theorem CompactCutIsotopy.integral_actual_ambient_quotient_patch
    (A : CompactCutIsotopy Γ C) (L : C(ℝ × (ℝ × ℝ),ℍ))
    (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hProj : ∀ t (z : ℍ), OrbitSurface.projection Γ (L (t,(z.re,Real.log z.im))) =
      A.map t (OrbitSurface.projection Γ z))
    (hZero : ∀ z : ℍ, L (0,(z.re,Real.log z.im)) = z)
    (hDeck : ∀ (a : Γ) (t : ℝ) (z : ℍ), L (t,((a • z).re,Real.log (a • z).im)) =
      a • L (t,(z.re,Real.log z.im)))
    (t : ℝ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hPatch : Set.InjOn (fun p : ℝ × ℝ => OrbitSurface.projection Γ (logHeightPoint p.2 p.1)) S)
    (g : OrbitSurface Γ → ℝ) (hg : StronglyMeasurable g) :
    let π := OrbitSurface.projection Γ
    let x (z : ℝ × (ℝ × ℝ)) := (L z).re
    let y (z : ℝ × (ℝ × ℝ)) := (L z).im
    (∫ w in A.map t '' ((fun p : ℝ × ℝ => π (logHeightPoint p.2 p.1)) '' S), g w ∂(OrbitSurface.area Γ)) =
      ∫ p in S, poincarePullbackDensity x y (0,(1,0)) (0,(0,1)) (t,p) *
        g (A.map t (π (logHeightPoint p.2 p.1))) := by
  let π := OrbitSurface.projection Γ
  let Q (p : ℝ × ℝ) := logHeightPoint p.2 p.1
  let X : Set ℍ := (fun p => L (t,p)) '' S
  have hAQ (p : ℝ × ℝ) : π (L (t,p)) = A.map t (π (Q p)) := by
    have h := hProj t (Q p)
    change π (L (t,(p.1,Real.log (Real.exp p.2)))) = _ at h
    simpa only [Real.log_exp] using h
  have hPX : Set.InjOn π X := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hpq
    rw [hAQ,hAQ] at hpq
    rw [hPatch hp hq ((A.map t).injective hpq)]
  have hImg : A.map t '' ((π ∘ Q) '' S) = π '' X := by
    simp only [X,image_image]
    exact congrArg (fun f : ℝ × ℝ → OrbitSurface Γ => f '' S) (funext fun p => (hAQ p).symm)
  obtain ⟨hI,hD⟩ := A.actual_smooth_ambient_lift_positive_jacobian L hL hProj hZero hDeck
  have hX : MeasurableSet X := measurable_actual_lift_patch L hL t S hS (hI t)
  have hM := OrbitSurface.measurePreserving_projection_area_restrict Γ hX hPX
  change (∫ w in A.map t '' ((π ∘ Q) '' S),g w ∂(OrbitSurface.area Γ)) = _
  rw [hImg,← hM.map_eq,integral_map hM.measurable.aemeasurable hg.aestronglyMeasurable]
  rw [integral_actual_lifted_ambient_area L hL t S hS (hI t) (hD t)]
  apply setIntegral_congr_fun hS
  intro p _
  change _ * g (π (L (t,p))) = _
  rw [hAQ]

end WP.Spectral.RelativeGeodesic
