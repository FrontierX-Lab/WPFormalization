import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAmbientAnnulusAgreement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAnnulusAreaSweep
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicIntegratedPoincareFlux
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPoincareFluxFrameInvariance
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeparatedCutReturn

/-! The ambient one-form integrated along the exact original contour is
the spectral endpoint sweep of its actual moving annulus. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
open Function MeasureTheory Set
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

private theorem fderiv_eq_of_same_original_parameter_square
    (x y : ℝ × ℝ → ℝ) (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (he : EqOn x y (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    fderiv ℝ x p = fderiv ℝ y p := by
  have h := (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one) p hp
  exact ((hx p).hasFDerivAt.hasFDerivWithinAt.fderivWithin h).symm.trans
    ((fderivWithin_congr he (he hp)).trans ((hy p).hasFDerivAt.hasFDerivWithinAt.fderivWithin h))

private theorem integral_original_square_swap (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F (t,s)) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F (t,s) := by
  let I := Ioc (0 : ℝ) 1
  have hI : Integrable F ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact (integral_integral_swap (f := fun t s => F (t,s)) hI).symm

private theorem continuous_poincare_coefficient (L : ℝ × ℝ → ℍ)
    (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ))) (a b : ℝ × ℝ) :
    Continuous (poincarePullbackDensity (fun p => (L p).re) (fun p => (L p).im) a b) := by
  let x (p : ℝ × ℝ) := (L p).re
  let y (p : ℝ × ℝ) := (L p).im
  have hx : ContDiff ℝ 1 x := (Complex.reCLM.contDiff.comp hL).of_le (by simp)
  have hy : ContDiff ℝ 1 y := (Complex.imCLM.contDiff.comp hL).of_le (by simp)
  have hxd (v : ℝ × ℝ) : Continuous (fun p => fderiv ℝ x p v) :=
    (hx.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hyd (v : ℝ × ℝ) : Continuous (fun p => fderiv ℝ y p v) :=
    (hy.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (((hxd a).mul (hyd b)).sub ((hxd b).mul (hyd a))).div (hy.continuous.pow 2)
    (fun p => pow_ne_zero 2 (L p).im_ne_zero)

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
  {n : ℕ} {f : Fin n → ClosedLoop (Space Γ C)} {motion : ℕ → CompactCutIsotopy Γ C}

/-- The literal initial path of a coherent annulus extends to a globally
smooth regular lift of the same written original contour, with its deck
period and its actual starting frame. -/
theorem StraighteningAnnulus.exists_original_regular_initial_cover_path
    (A : StraighteningAnnulus f motion) (k : ℕ) (i : Fin n)
    (hSmooth : smoothClosedLoop Γ C (f i)) :
    ∃ q : ℝ → ℍ, ContDiff ℝ ∞ (fun s => (q s : ℂ)) ∧
      (∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0) ∧
      (∀ t, q (t + 1) = A.deck i • q t) ∧
      (∀ s : unitInterval, OrbitSurface.projection Γ (q s.val) = ((f i).map s).val) ∧
      ∀ s : unitInterval, q s.val = A.frame i • (A.trace i).initialPoint s.val := by
  let π := OrbitSurface.projection Γ
  obtain ⟨p,δ,hp,hRegular,hProj,hDeck⟩ :=
    smoothClosedLoop_exists_smooth_regular_deck_lift Γ (f i) hSmooth
  let Z (s : unitInterval) := A.lift k i (0,s)
  have hZ (s : unitInterval) : π (Z s) = ((f i).map s).val := by
    have h := A.projected k i 0 s
    change π (Z s) = (motion k).map 0 ((f i).map s).val at h
    simpa only [(motion k).start,Homeomorph.refl_apply,id_eq] using h
  have hF : π (p 0) = π (Z 0) := (hProj 0).trans (hZ 0).symm
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ (p 0) (Z 0)).mp hF
  let q (s : ℝ) := a • p s
  obtain ⟨hq,hqReg⟩ := contDiff_regular_actual_mobius_lift (a : SL(2, ℝ)) p hp hRegular
  have hqC : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hP (s : unitInterval) : π (q s.val) = ((f i).map s).val :=
    (OrbitSurface.projection_smul Γ a (p s.val)).trans (hProj s)
  have hStart : ∀ s : unitInterval, q s.val = Z s :=
    congrFun ((OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      (hqC.comp continuous_subtype_val) ((A.lift k i).continuous.comp (continuous_const.prodMk continuous_id))
      (funext fun s => (hP s).trans (hZ s).symm) (0 : unitInterval) ha)
  have hQD (t : ℝ) : q (t + 1) = (a * δ * a⁻¹) • q t := by
    change a • p (t+1) = _
    rw [hDeck]
    simp only [q,mul_smul,inv_smul_smul]
  have hQ0 : (a * δ * a⁻¹) • q 0 = A.deck i • q 0 := by
    change _ = (A.deck i : SL(2, ℝ)) • q 0
    rw [← hQD 0]
    rw [zero_add]
    calc
      q 1 = Z 1 := hStart (1 : unitInterval)
      _ = (A.deck i : SL(2, ℝ)) • Z 0 := A.seam k i 0
      _ = _ := congrArg (fun z : ℍ => (A.deck i : SL(2, ℝ)) • z) (hStart 0).symm
  have hAD := IsCancelSMul.right_cancel (a * δ * a⁻¹) (A.deck i) (q 0) hQ0
  exact ⟨q,hq,hqReg,fun t => hAD ▸ hQD t,hP,fun s => (hStart s).trans (A.start k i s)⟩

/-- The ambient integrated flux on the exact original contour equals its
original endpoint sweep, with its specified written parameter. -/
theorem StraighteningAnnulus.integrated_actual_ambient_flux_eq_endpointSweep
    (A : StraighteningAnnulus f motion) (k : ℕ) (i : Fin n)
    (hSmooth : smoothClosedLoop Γ C (f i))
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hProj : ∀ t (z : ℍ), OrbitSurface.projection Γ (L (t,(z.re,Real.log z.im))) =
      (motion k).map t (OrbitSurface.projection Γ z))
    (hZero : ∀ z : ℍ, L (0,(z.re,Real.log z.im)) = z)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ)))
    (hOriginal : ∀ s : unitInterval, q s.val = A.frame i • (A.trace i).initialPoint s.val) :
    let w (s : ℝ) := ((q s).re,Real.log (q s).im)
    let x (p : ℝ × (ℝ × ℝ)) := (L p).re
    let y (p : ℝ × (ℝ × ℝ)) := (L p).im
    (∫ s in (0 : ℝ)..1, integratedPoincareFlux x y (deriv w s) (w s)) =
      A.endpointSweep k i := by
  obtain ⟨Z,hZ,hSquare,hSweep⟩ := A.exists_actual_poincare_area_sweep k i hSmooth
  let P := A.frame i
  let w (s : ℝ) := ((q s).re,Real.log (q s).im)
  let x (p : ℝ × (ℝ × ℝ)) := (L p).re
  let y (p : ℝ × (ℝ × ℝ)) := (L p).im
  let H (p : ℝ × ℝ) := (p.1,w p.2)
  let Y (p : ℝ × ℝ) := L (H p)
  let X (p : ℝ × ℝ) := P • Z p
  let F := poincarePullbackDensity (fun p => (Z p).re) (fun p => (Z p).im) (1,0) (0,1)
  have hw : ContDiff ℝ ∞ w :=
    (Complex.reCLM.contDiff.comp hq).prodMk
      ((Complex.imCLM.contDiff.comp hq).log (fun s => (q s).im_ne_zero))
  have hH : ContDiff ℝ ∞ H := contDiff_fst.prodMk (hw.comp contDiff_snd)
  have hY : ContDiff ℝ ∞ (fun p => (Y p : ℂ)) := hL.comp hH
  have hX : ContDiff ℝ ∞ (fun p => (X p : ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_moebius_curve P hZ.contDiffAt
  have hEq : EqOn X Y (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    let t' : unitInterval := ⟨t,ht⟩
    let s' : unitInterval := ⟨s,hs⟩
    have hXY := A.actual_ambient_lift_eq_original_annulus k i L hProj hZero t' s'
    have hZo := hSquare t' s'
    change P • Z (t,s) = L (t,w s)
    change Z (t,s) = P⁻¹ • A.lift k i (t',s') at hZo
    rw [hZo,smul_inv_smul]
    have hOrig := hOriginal s'
    change q s = P • (A.trace i).initialPoint s at hOrig
    change L (t,((P • (A.trace i).initialPoint s).re,Real.log (P • (A.trace i).initialPoint s).im)) =
      A.lift k i (t',s') at hXY
    rw [← hOrig] at hXY
    exact hXY.symm
  have hEqX : EqOn (fun p => (X p).re) (fun p => (Y p).re)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun p hp => congrArg UpperHalfPlane.re (hEq hp)
  have hEqY : EqOn (fun p => (X p).im) (fun p => (Y p).im)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun p hp => congrArg UpperHalfPlane.im (hEq hp)
  have hx : Differentiable ℝ x := (Complex.reCLM.contDiff.comp hL).differentiable (by simp)
  have hy : Differentiable ℝ y := (Complex.imCLM.contDiff.comp hL).differentiable (by simp)
  have hTangent (t s : ℝ) :
      fderiv ℝ H (t,s) (1,0) = (1,0) ∧ fderiv ℝ H (t,s) (0,1) = (0,deriv w s) := by
    have hD := (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,s))).prodMk
      ((hw.differentiable (by simp) s).hasFDerivAt.comp (t,s)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (t,s))))
    change HasFDerivAt H _ (t,s) at hD
    rw [hD.fderiv]
    constructor
    · change (1,(fderiv ℝ w s) 0) = (1,0)
      rw [map_zero]
    · rfl
  have hLocal (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
      poincarePullbackDensity x y (1,0) (0,deriv w s) (t,w s) = F (t,s) := by
    have hD := poincare_pullback_density_comp x y H (t,s) (1,0) (0,1)
      (hx (H (t,s))) (hy (H (t,s))) (hH.differentiable (by simp) (t,s))
    rw [(hTangent t s).1,(hTangent t s).2] at hD
    refine hD.symm.trans ?_
    change poincarePullbackDensity (fun p => (Y p).re) (fun p => (Y p).im) (1,0) (0,1) (t,s) = _
    have hr := fderiv_eq_of_same_original_parameter_square (fun p => (X p).re) (fun p => (Y p).re)
      ((Complex.reCLM.contDiff.comp hX).differentiable (by simp))
      ((Complex.reCLM.contDiff.comp hY).differentiable (by simp)) hEqX (t,s) ⟨ht,hs⟩
    have hi := fderiv_eq_of_same_original_parameter_square (fun p => (X p).im) (fun p => (Y p).im)
      ((Complex.imCLM.contDiff.comp hX).differentiable (by simp))
      ((Complex.imCLM.contDiff.comp hY).differentiable (by simp)) hEqY (t,s) ⟨ht,hs⟩
    have hCompare :
        poincarePullbackDensity (fun p => (Y p).re) (fun p => (Y p).im) (1,0) (0,1) (t,s) =
          poincarePullbackDensity (fun p => (X p).re) (fun p => (X p).im) (1,0) (0,1) (t,s) := by
      have he : (X (t,s)).im = (Y (t,s)).im := hEqY (x := (t,s)) ⟨ht,hs⟩
      simp only [poincarePullbackDensity,hr,hi,he]
    exact hCompare.trans (poincare_pullback_density_smul_eq P Z (t,s) (1,0) (0,1)
      (hZ.differentiable (by simp) (t,s)))
  have hSub : (∫ s in (0 : ℝ)..1, integratedPoincareFlux x y (deriv w s) (w s)) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F (t,s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    change (∫ t in (0 : ℝ)..1, poincarePullbackDensity x y (1,0) (0,deriv w s) (t,w s)) = _
    apply intervalIntegral.integral_congr
    intro t ht
    exact hLocal t s (by simpa only [uIcc_of_le zero_le_one] using ht)
      (by simpa only [uIcc_of_le zero_le_one] using hs)
  exact hSub.trans ((integral_original_square_swap F (continuous_poincare_coefficient Z hZ _ _)).trans hSweep)

end WP.Spectral.RelativeGeodesic
