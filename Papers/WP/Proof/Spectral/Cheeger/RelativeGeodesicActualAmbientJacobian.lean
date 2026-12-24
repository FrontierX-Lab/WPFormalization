import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualSmoothAmbientLift
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPoincareFluxConservation
import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiAreaChange
import Mathlib.Topology.Order.IntermediateValue

/-! The actual lifted ambient maps are injective and have a positive
spatial Jacobian in the original logarithmic-height domain. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Filter Function Set
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicCusps (real_contMDiffAt_of_complex)

namespace WP.Spectral.RelativeGeodesic

/-- The signed Jacobian in the two given physical coordinate directions. -/
theorem original_realPair_det (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    D.det = (D (1,0)).1 * (D (0,1)).2 - (D (0,1)).1 * (D (1,0)).2 := by
  change LinearMap.det D.toLinearMap = _
  rw [← LinearMap.det_toMatrix (.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr]

private theorem continuously_nonzero_det_pos {J : ℝ → ℝ} (hJ : Continuous J)
    (hne : ∀ t, J t ≠ 0) (hzero : 0 < J 0) (t : ℝ) : 0 < J t := by
  by_contra! hneg
  by_cases ht : 0 ≤ t
  · obtain ⟨s,_,hs⟩ := intermediate_value_Icc' ht hJ.continuousOn
      (show (0 : ℝ) ∈ Icc (J t) (J 0) from ⟨hneg,hzero.le⟩)
    exact hne s hs
  · obtain ⟨s,_,hs⟩ := intermediate_value_Icc (le_of_not_ge ht) hJ.continuousOn
      (show (0 : ℝ) ∈ Icc (J t) (J 0) from ⟨hneg,hzero.le⟩)
    exact hne s hs

private theorem det_positive_of_actual_smooth_local_inverses
    (F : ℝ × (ℝ × ℝ) → ℝ × ℝ) (hF : ContDiff ℝ 2 F)
    (hbase : ∀ p, 0 < (fderiv ℝ (fun z => F (0,z)) p).det)
    (hLocal : ∀ t p, ∃ G : ℝ × ℝ → ℝ × ℝ, DifferentiableAt ℝ G (F (t,p)) ∧
      (fun q => G (F (t,q))) =ᶠ[𝓝 p] id)
    (t : ℝ) (p : ℝ × ℝ) : 0 < (fderiv ℝ (fun z => F (t,z)) p).det := by
  let i := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hSlice (s : ℝ) : HasFDerivAt (fun z => F (s,z)) ((fderiv ℝ F (s,p)).comp i) p :=
    (hF.differentiable (by norm_num) (s,p)).hasFDerivAt.comp p
      ((hasFDerivAt_const s p).prodMk (hasFDerivAt_id p))
  have hJ : Continuous (fun s : ℝ => (fderiv ℝ (fun z => F (s,z)) p).det) := by
    simp_rw [(hSlice _).fderiv]
    exact ContinuousLinearMap.continuous_det.comp
      (((hF.continuous_fderiv (by norm_num)).comp (continuous_id.prodMk continuous_const)).clm_comp continuous_const)
  apply continuously_nonzero_det_pos hJ _ (hbase p)
  intro s hs
  obtain ⟨G,hG,hEq⟩ := hLocal s p
  have hDer := (hG.hasFDerivAt.comp p (hSlice s)).congr_of_eventuallyEq hEq.symm
  have hId := hDer.fderiv
  rw [(hasFDerivAt_id p).fderiv] at hId
  have hDet := congrArg ContinuousLinearMap.det hId
  change LinearMap.det (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
    LinearMap.det ((fderiv ℝ G (F (s,p))).toLinearMap.comp ((fderiv ℝ F (s,p)).comp i).toLinearMap) at hDet
  rw [LinearMap.det_id,LinearMap.det_comp,← (hSlice s).fderiv] at hDet
  change 1 = _ * (fderiv ℝ (fun z => F (s,z)) p).det at hDet
  rw [hs,mul_zero] at hDet
  exact one_ne_zero hDet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Positive physical Jacobians for the actual global ambient lift.
The source still uses the original logarithmic-height chart and the
target pair is actual physical horizontal coordinate and height. -/
theorem CompactCutIsotopy.actual_smooth_ambient_lift_positive_jacobian
    (A : CompactCutIsotopy Γ C) (L : C(ℝ × (ℝ × ℝ),ℍ))
    (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hProj : ∀ t z, OrbitSurface.projection Γ (L (t,(z.re,Real.log z.im))) =
      A.map t (OrbitSurface.projection Γ z))
    (hZero : ∀ z : ℍ, L (0,(z.re,Real.log z.im)) = z)
    (hDeck : ∀ (a : Γ) (t : ℝ) (z : ℍ), L (t,((a • z).re,Real.log (a • z).im)) =
      a • L (t,(z.re,Real.log z.im))) :
    let H (p : ℝ × (ℝ × ℝ)) := ((L p).re,(L p).im)
    (∀ t : ℝ, Injective (fun p => H (t,p))) ∧
      ∀ t p, 0 < (fderiv ℝ (fun q => H (t,q)) p).det := by
  let π := OrbitSurface.projection Γ
  let Q (w : ℝ × ℝ) := logHeightPoint w.2 w.1
  let e (z : ℍ) := (z.re,Real.log z.im)
  let χ := Complex.equivRealProdCLM
  let H (p : ℝ × (ℝ × ℝ)) := ((L p).re,(L p).im)
  have heQ (q : ℝ × ℝ) : e (Q q) = q := by
    ext
    · rfl
    · exact Real.log_exp _
  have hQE (z : ℍ) : Q (e z) = z := by
    apply UpperHalfPlane.ext_re_im
    · rfl
    · exact Real.exp_log z.im_pos
  have hQ : Continuous Q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (χ.symm.continuous.comp (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)))
  have hH : ContDiff ℝ ∞ H := χ.contDiff.comp hL
  have hLP (t : ℝ) (p : ℝ × ℝ) : π (L (t,p)) = A.map t (π (Q p)) := by
    simpa only [e,heQ] using hProj t (Q p)
  have hE (z : ℍ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) e z := by
    let f (x : ℂ) := (x.re,Real.log x.im)
    have hf : ContDiffAt ℝ (⊤ : ℕ∞) f (z : ℂ) :=
      Complex.reCLM.contDiff.contDiffAt.prodMk
        ((Real.contDiffAt_log.mpr z.im_ne_zero).comp (z : ℂ) Complex.imCLM.contDiff.contDiffAt)
    exact hf.contMDiffAt.comp z
      ((real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe z)).of_le le_top)
  refine ⟨?_,?_⟩
  · intro t p q hEq
    have hLq : L (t,p) = L (t,q) :=
      UpperHalfPlane.ext_re_im (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
    have hπ : π (Q p) = π (Q q) := (A.map t).injective
      ((hLP t p).symm.trans ((congrArg π hLq).trans (hLP t q)))
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ (Q p) (Q q)).mp hπ
    have hDeck' : L (t,e (a • Q p)) = a • L (t,p) := by
      have hx := hDeck a t (Q p)
      change L (t,e (a • Q p)) = a • L (t,e (Q p)) at hx
      rw [heQ] at hx
      exact hx
    have hfix : a • L (t,p) = L (t,p) := by
      rw [← hDeck',ha,heQ,hLq]
    have hOne : a = 1 := IsCancelSMul.eq_one_of_smul hfix
    rw [hOne,one_smul] at ha
    exact (heQ p).symm.trans ((congrArg e ha).trans (heQ q))
  · apply det_positive_of_actual_smooth_local_inverses H (hH.of_le (by simp))
    · intro p
      have hStart : (fun q => H (0,q)) = fun q => (q.1,Real.exp q.2) := by
        funext q
        have hz := hZero (Q q)
        change L (0,e (Q q)) = Q q at hz
        rw [heQ] at hz
        exact congrArg (fun z : ℍ => (z.re,z.im)) hz
      rw [hStart]
      have hD := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
        ((Real.hasDerivAt_exp p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
      change HasFDerivAt (fun q : ℝ × ℝ => (q.1,Real.exp q.2)) _ p at hD
      rw [hD.fderiv,original_realPair_det]
      simpa using Real.exp_pos p.2
    · intro t p
      let z := Q p
      let loc := OrbitSurface.localInverse Γ z
      let I (w : ℝ × ℝ) := UpperHalfPlane.ofComplex (χ.symm w)
      let G (w : ℝ × ℝ) := e (loc ((A.map t).symm (π (I w))))
      have hz : z ∈ loc.target :=
        (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
      have hπz : π z ∈ loc.source := by
        simpa only [loc,OrbitSurface.localInverse_symm] using loc.map_target hz
      have hIL (q : ℝ × ℝ) : I (H (t,q)) = L (t,q) := UpperHalfPlane.ofComplex_apply _
      have hLπ (q : ℝ × ℝ) : (A.map t).symm (π (I (H (t,q)))) = π (Q q) := by
        rw [hIL,hLP,(A.map t).symm_apply_apply]
      have hI : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) I (H (t,p)) := by
        apply (real_contMDiffAt_of_complex
          (UpperHalfPlane.contMDiffAt_ofComplex (L (t,p)).im_pos)).of_le
          (show (⊤ : ℕ∞) ≤ ω from le_top) |>.comp (H (t,p))
        exact χ.symm.contDiff.contMDiff.contMDiffAt
      have hP : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
          (fun w => (A.map t).symm (π (I w))) (H (t,p)) :=
        (A.smooth_inverse t).contMDiffAt.comp _ (
          ((real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ (I (H (t,p))))).of_le le_top).comp _ hI)
      have hLoc := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ z hπz)).of_le
        (show (⊤ : ℕ∞) ≤ ω from le_top)
      rw [← hLπ p] at hLoc
      have hLG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
          (fun w => loc ((A.map t).symm (π (I w)))) (H (t,p)) :=
        hLoc.comp (H (t,p)) hP
      have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) G (H (t,p)) :=
        (hE (loc ((A.map t).symm (π (I (H (t,p))))))).comp (H (t,p)) hLG
      refine ⟨G,hg.contDiffAt.differentiableAt (by simp),?_⟩
      filter_upwards [hQ.continuousAt (loc.open_target.mem_nhds hz)] with q hq
      change e (loc ((A.map t).symm (π (I (H (t,q)))))) = q
      rw [hLπ]
      have hr : loc (π (Q q)) = Q q := by
        simpa only [loc,OrbitSurface.localInverse_symm] using loc.right_inv hq
      rw [hr,heQ]

end WP.Spectral.RelativeGeodesic
