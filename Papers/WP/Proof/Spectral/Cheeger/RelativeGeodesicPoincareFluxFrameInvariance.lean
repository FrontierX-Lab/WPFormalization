import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAmbientJacobian

/-! Oriented Poincaré flux is unchanged by the original special-linear
coordinate frames, including the deck transitions on overlapping sheets. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane

namespace WP.Spectral.RelativeGeodesic

private theorem realPair_wedge_map (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    (D u).1 * (D v).2 - (D v).1 * (D u).2 = D.det * (u.1 * v.2 - v.1 * u.2) := by
  let A := ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v)
  have h₁ : A (1,0) = u := by simp [A]
  have h₂ : A (0,1) = v := by simp [A]
  have hDet := LinearMap.det_comp D.toLinearMap A.toLinearMap
  change (D.comp A).det = D.det * A.det at hDet
  rw [original_realPair_det (D.comp A),original_realPair_det A] at hDet
  simpa only [ContinuousLinearMap.comp_apply,h₁,h₂] using hDet

/-- The actual ordered pullback area coefficient is invariant under
every original special-linear coordinate change. -/
theorem poincare_pullback_density_smul_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : SL(2, ℝ)) (F : E → ℍ) (p a b : E)
    (hF : DifferentiableAt ℝ (fun q => (F q : ℂ)) p) :
    poincarePullbackDensity (fun q => (P • F q).re) (fun q => (P • F q).im) a b p =
      poincarePullbackDensity (fun q => (F q).re) (fun q => (F q).im) a b p := by
  let χ := Complex.equivRealProdCLM
  let z := F p
  let G := Matrix.SpecialLinearGroup.mapGL ℝ P
  let D := fderiv ℝ (fun q => (F q : ℂ)) p
  let T := UpperHalfPlane.smulFDeriv G z
  let S := χ.toContinuousLinearMap.comp (T.comp χ.symm.toContinuousLinearMap)
  have hD : HasFDerivAt (fun q => (F q : ℂ)) D p := hF.hasFDerivAt
  have hT : HasFDerivAt (fun q => ((P • F q : ℍ) : ℂ)) (T.comp D) p := by
    have h := (UpperHalfPlane.hasStrictFDerivAt_smul G z).hasFDerivAt.comp p hD
    convert h using 1
    funext q
    simp only [Function.comp_apply,UpperHalfPlane.ofComplex_apply]
    rfl
  have hRe : HasFDerivAt (fun q => (F q).re) (Complex.reCLM.comp D) p :=
    Complex.reCLM.hasFDerivAt.comp p hD
  have hIm : HasFDerivAt (fun q => (F q).im) (Complex.imCLM.comp D) p :=
    Complex.imCLM.hasFDerivAt.comp p hD
  have hNewRe : HasFDerivAt (fun q => (P • F q).re) (Complex.reCLM.comp (T.comp D)) p :=
    Complex.reCLM.hasFDerivAt.comp p hT
  have hNewIm : HasFDerivAt (fun q => (P • F q).im) (Complex.imCLM.comp (T.comp D)) p :=
    Complex.imCLM.hasFDerivAt.comp p hT
  have hSdet : S.det = T.det := LinearMap.det_conj T.toLinearMap χ.toLinearEquiv
  have hS (v : E) : S (χ (D v)) = χ (T (D v)) := by
    simp only [S,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,χ.symm_apply_apply]
  have hAction : (P • z).im = z.im / Complex.normSq (UpperHalfPlane.denom G z) := by
    change (G • z).im = _
    have h := UpperHalfPlane.im_smul_eq_div_normSq G z
    simpa only [G,Matrix.SpecialLinearGroup.det_mapGL,Units.val_one,abs_one,one_mul] using h
  have hDet : T.det = 1 / ‖UpperHalfPlane.denom G z‖^4 := by
    rw [show T = UpperHalfPlane.smulFDeriv G z from rfl,UpperHalfPlane.det_smulFDeriv]
    simp [G,Matrix.SpecialLinearGroup.det_mapGL]
  rw [poincarePullbackDensity,poincarePullbackDensity,hRe.fderiv,hIm.fderiv,hNewRe.fderiv,hNewIm.fderiv]
  change ((χ (T (D a))).1 * (χ (T (D b))).2 - (χ (T (D b))).1 * (χ (T (D a))).2) /
      (P • z).im^2 = ((χ (D a)).1 * (χ (D b)).2 - (χ (D b)).1 * (χ (D a)).2) / z.im^2
  rw [← hS a,← hS b,realPair_wedge_map,hSdet,hDet,hAction,Complex.normSq_eq_norm_sq]
  have hN : ‖UpperHalfPlane.denom G z‖ ≠ 0 := norm_ne_zero_iff.mpr (UpperHalfPlane.denom_ne_zero G z)
  field_simp [hN,z.im_ne_zero]

/-- Pulling the two original tangent directions through a differentiable
chart gives the same oriented Poincaré coefficient. -/
theorem poincare_pullback_density_comp
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x y : V → ℝ) (H : E → V) (p a b : E)
    (hx : DifferentiableAt ℝ x (H p)) (hy : DifferentiableAt ℝ y (H p))
    (hH : DifferentiableAt ℝ H p) :
    poincarePullbackDensity (x ∘ H) (y ∘ H) a b p =
      poincarePullbackDensity x y (fderiv ℝ H p a) (fderiv ℝ H p b) (H p) := by
  rw [poincarePullbackDensity,poincarePullbackDensity,
    (hx.hasFDerivAt.comp p hH.hasFDerivAt).fderiv,(hy.hasFDerivAt.comp p hH.hasFDerivAt).fderiv]
  rfl

end WP.Spectral.RelativeGeodesic
