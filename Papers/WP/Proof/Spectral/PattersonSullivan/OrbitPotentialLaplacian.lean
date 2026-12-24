import Papers.WP.Proof.Spectral.PattersonSullivan.OrbitKernelMajorants
import Papers.WP.Proof.Spectral.ActualQuotientPDE

/-! The exact termwise Laplacian of the convergent Poincaré series,
and the corresponding positive function on the original quotient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Filter Set Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology Laplacian

namespace WP.V5.Spectral.PattersonSullivan
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving

private theorem isOpen_positiveHeight : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private theorem eventually_positiveHeight {z : ℂ} (hz : 0 < z.im) :
    ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im := isOpen_positiveHeight.mem_nhds hz

theorem centeredKernel_contDiffAt (p : ℍ) (s : ℝ) {z : ℂ} (hz : 0 < z.im) (n : ℕ∞) :
    ContDiffAt ℝ n (centeredKernel p s) z :=
  (contDiffAt_coshPoincareKernel s (centerNormalize_mem p hz) n).comp z
    ((analyticAt_centerNormalize p z).restrictScalars (𝕜 := ℝ)).contDiffAt

private theorem eventually_fderiv_centeredKernel (p : ℍ) (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    fderiv ℝ (centeredKernel p s) =ᶠ[𝓝 z] centeredGradient p s := by
  filter_upwards [eventually_positiveHeight hz] with w hw
  exact (centeredKernel_hasFDerivAt p s hw).fderiv

private theorem centeredHessian_continuousAt (p : ℍ) (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (centeredHessian p s) z := by
  have hK : ContDiffAt ℝ 3 (centeredKernel p s) z := centeredKernel_contDiffAt p s hz 3
  have hDD : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (centeredKernel p s))) z :=
    (hK.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hEq : centeredHessian p s =ᶠ[𝓝 z] fderiv ℝ (fderiv ℝ (centeredKernel p s)) := by
    filter_upwards [eventually_positiveHeight hz] with w hw
    rw [(eventually_fderiv_centeredKernel p s hw).fderiv_eq,
      (centeredGradient_hasFDerivAt p s hw).fderiv]
  exact hDD.continuousAt.congr_of_eventuallyEq hEq

private theorem summedOrbitHessian_continuousAt {G : Subgroup SL(2,ℝ)} {s : ℝ}
    (hs : 0 ≤ s) (hS : liftPoincareConverges G s) {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (summedOrbitHessian G s) z := by
  obtain ⟨r,hr,C₀,C₁,C₂,hmaj⟩ := exists_orbitKernel_majorants hz hs G
  have hzU : z ∈ ball z r := mem_ball_self hr
  have hCont (g : G) : ContinuousOn (planeOrbitHessian G s g) (ball z r) :=
    fun w hw => (centeredHessian_continuousAt (g • UpperHalfPlane.I) s (hmaj w hw).1).continuousWithinAt
  have hC : ContinuousOn (summedOrbitHessian G s) (ball z r) :=
    continuousOn_tsum hCont ((baseOrbitWeight_summable hS).mul_left C₂)
      (fun g w hw => ((hmaj w hw).2 g).2.2)
  exact (hC z hzU).continuousAt (isOpen_ball.mem_nhds hzU)

theorem planeOrbitPotential_contDiffOn {G : Subgroup SL(2,ℝ)} {s : ℝ}
    (hs : 0 ≤ s) (hS : liftPoincareConverges G s) :
    ContDiffOn ℝ 2 (planeOrbitPotential G s) ActualPDE.upperHalfPlaneSet := by
  have hGrad : ContDiffOn ℝ 1 (summedOrbitGradient G s) ActualPDE.upperHalfPlaneSet := by
    change ContDiffOn ℝ (0+1) _ _
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0)
      (show IsOpen ActualPDE.upperHalfPlaneSet from isOpen_positiveHeight)).mpr
    refine ⟨fun z hz => (summedOrbitGradient_hasFDerivAt hs hS hz).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hHess : ContinuousOn (summedOrbitHessian G s) ActualPDE.upperHalfPlaneSet :=
      fun _ hz => (summedOrbitHessian_continuousAt hs hS hz).continuousWithinAt
    exact (contDiffOn_zero.mpr hHess).congr
      (fun _ hz => (summedOrbitGradient_hasFDerivAt hs hS hz).fderiv)
  change ContDiffOn ℝ (1+1) _ _
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1)
    (show IsOpen ActualPDE.upperHalfPlaneSet from isOpen_positiveHeight)).mpr
  refine ⟨fun z hz => (planeOrbitPotential_hasFDerivAt hs hS hz).differentiableAt.differentiableWithinAt,
    by simp, hGrad.congr ?_⟩
  exact fun z hz => (planeOrbitPotential_hasFDerivAt hs hS hz).fderiv

private theorem twice_fderiv_planeOrbitPotential {G : Subgroup SL(2,ℝ)} {s : ℝ}
    (hs : 0 ≤ s) (hS : liftPoincareConverges G s) {z : ℂ} (hz : 0 < z.im) :
    fderiv ℝ (fderiv ℝ (planeOrbitPotential G s)) z = summedOrbitHessian G s z := by
  have hEq : fderiv ℝ (planeOrbitPotential G s) =ᶠ[𝓝 z] summedOrbitGradient G s := by
    filter_upwards [eventually_positiveHeight hz] with w hw
    exact (planeOrbitPotential_hasFDerivAt hs hS hw).fderiv
  exact hEq.fderiv_eq.trans (summedOrbitGradient_hasFDerivAt hs hS hz).fderiv

private theorem twice_fderiv_planeOrbitKernel (G : Subgroup SL(2,ℝ)) (s : ℝ) (g : G)
    {z : ℂ} (hz : 0 < z.im) :
    fderiv ℝ (fderiv ℝ (planeOrbitKernel G s g)) z = planeOrbitHessian G s g z :=
  (eventually_fderiv_centeredKernel (g • UpperHalfPlane.I) s hz).fderiv_eq.trans
    (centeredGradient_hasFDerivAt (g • UpperHalfPlane.I) s hz).fderiv

private theorem laplacian_planeOrbitKernel (G : Subgroup SL(2,ℝ)) (s : ℝ) (g : G)
    {z : ℂ} (hz : 0 < z.im) :
    Δ (planeOrbitKernel G s g) z = planeOrbitHessian G s g z 1 1 +
      planeOrbitHessian G s g z Complex.I Complex.I := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,twice_fderiv_planeOrbitKernel G s g hz]

theorem laplacian_planeOrbitPotential {G : Subgroup SL(2,ℝ)} {s : ℝ}
    (hs : 0 ≤ s) (hS : liftPoincareConverges G s) {z : ℂ} (hz : 0 < z.im) :
    Δ (planeOrbitPotential G s) z = ∑' g, Δ (planeOrbitKernel G s g) z := by
  obtain ⟨r,hr,C₀,C₁,C₂,hmaj⟩ := exists_orbitKernel_majorants hz hs G
  have hSum : Summable (fun g => planeOrbitHessian G s g z) :=
    .of_norm_bounded ((baseOrbitWeight_summable hS).mul_left C₂)
      (fun g => ((hmaj z (mem_ball_self hr)).2 g).2.2)
  let eval (v : ℂ) : (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) v)
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,twice_fderiv_planeOrbitPotential hs hS hz,laplacian_planeOrbitKernel G s _ hz]
  change eval 1 (∑' g, planeOrbitHessian G s g z) +
    eval Complex.I (∑' g, planeOrbitHessian G s g z) =
      ∑' g, (eval 1 (planeOrbitHessian G s g z) + eval Complex.I (planeOrbitHessian G s g z))
  rw [(eval 1).map_tsum hSum,(eval Complex.I).map_tsum hSum]
  exact ((hSum.map (eval 1) (eval 1).continuous).tsum_add
    (hSum.map (eval Complex.I) (eval Complex.I).continuous)).symm

private theorem positiveLaplacian_planeOrbitKernel (G : Subgroup SL(2,ℝ)) (s : ℝ) (g : G)
    {z : ℂ} (hz : 0 < z.im) :
    -z.im^2 * Δ (planeOrbitKernel G s g) z =
      s*(1-s)*planeOrbitKernel G s g z+s*(s+1)*planeOrbitKernel G (s+2) g z := by
  let p := g • UpperHalfPlane.I
  have hK := centeredKernel_contDiffAt p s hz 2
  have h := positiveLaplacian_centeredKernel p s hz
  have hComp : Δ (fun w => (centeredKernel p s w : ℂ)) z =
      (Δ (centeredKernel p s) z : ℂ) := hK.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  rw [hComp] at h
  simp only [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_add,Complex.ofReal_inj] at h
  exact h

theorem positiveLaplacian_planeOrbitPotential {G : Subgroup SL(2,ℝ)} {s : ℝ}
    (hs : 0 ≤ s) (hS : liftPoincareConverges G s) {z : ℂ} (hz : 0 < z.im) :
    -z.im^2 * Δ (planeOrbitPotential G s) z =
      s*(1-s)*planeOrbitPotential G s z+s*(s+1)*planeOrbitPotential G (s+2) z := by
  have hSum₀ : Summable (fun g => planeOrbitKernel G s g z) :=
    orbitKernel_summable G hs hS ⟨z,hz⟩
  have hSum₂ : Summable (fun g => planeOrbitKernel G (s+2) g z) :=
    orbitKernel_summable G (by linarith) (liftPoincareConverges_mono hS (by linarith)) ⟨z,hz⟩
  rw [laplacian_planeOrbitPotential hs hS hz,← tsum_mul_left]
  simp_rw [positiveLaplacian_planeOrbitKernel G s _ hz]
  rw [(hSum₀.mul_left (s*(1-s))).tsum_add (hSum₂.mul_left (s*(s+1))),
    tsum_mul_left,tsum_mul_left]
  rfl

def quotientOrbitPotential (G : Subgroup SL(2,ℝ)) (s : ℝ) : OrbitSurface G → ℝ :=
  OrbitSurface.descend G (orbitPotential G s) (orbitPotential_smul G s)

@[simp] theorem quotientOrbitPotential_projection (G : Subgroup SL(2,ℝ)) (s : ℝ) (z : ℍ) :
    quotientOrbitPotential G s (OrbitSurface.projection G z) = orbitPotential G s z := rfl

theorem quotientOrbitPotential_pos (G : Subgroup SL(2,ℝ)) {s : ℝ}
    (hs : 0 ≤ s) (hS : liftPoincareConverges G s) (q : OrbitSurface G) :
    0 < quotientOrbitPotential G s q := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective G q
  exact orbitPotential_pos G hs hS z

variable {G : Subgroup SL(2,ℝ)} [DiscreteTopology G] [IsCancelSMul G ℍ]

private theorem eventually_zeroExtendedLift_quotientOrbitPotential (s : ℝ) {z : ℂ}
    (hz : 0 < z.im) :
    ActualPDE.zeroExtendedLift G (fun q => (quotientOrbitPotential G s q : ℂ)) =ᶠ[𝓝 z]
      Complex.ofRealCLM ∘ planeOrbitPotential G s := by
  filter_upwards [eventually_positiveHeight hz] with w hw
  rw [ActualPDE.zeroExtendedLift,dite_eq_left hw]
  rfl

theorem quotientOrbitPotential_lift_contDiffOn {s : ℝ} (hs : 0 ≤ s)
    (hS : liftPoincareConverges G s) :
    ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift G (fun q => (quotientOrbitPotential G s q : ℂ)))
      ActualPDE.upperHalfPlaneSet :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (planeOrbitPotential_contDiffOn hs hS)).congr
    (fun z hz => (eventually_zeroExtendedLift_quotientOrbitPotential (G := G) s hz).eq_of_nhds)

theorem positiveHyperbolicExpression_quotientOrbitPotential {s : ℝ} (hs : 0 ≤ s)
    (hS : liftPoincareConverges G s) (z : ℍ) :
    ActualPDE.positiveHyperbolicExpression G (fun q => (quotientOrbitPotential G s q : ℂ)) z =
      (s*(1-s):ℝ) • (quotientOrbitPotential G s (OrbitSurface.projection G z) : ℂ) +
      (s*(s+1):ℝ) • (quotientOrbitPotential G (s+2) (OrbitSurface.projection G z) : ℂ) := by
  unfold ActualPDE.positiveHyperbolicExpression
  rw [(laplacian_congr_nhds
    (eventually_zeroExtendedLift_quotientOrbitPotential (G := G) s z.im_pos)).eq_of_nhds]
  have hD := ((planeOrbitPotential_contDiffOn hs hS) (z : ℂ) z.im_pos).contDiffAt
    (isOpen_positiveHeight.mem_nhds z.im_pos)
  rw [hD.laplacian_CLM_comp_left (l := Complex.ofRealCLM)]
  simp only [Function.comp_apply,Complex.real_smul,Complex.ofRealCLM_apply,← Complex.ofReal_mul,
    ← Complex.ofReal_add,← Complex.ofReal_neg,Complex.ofReal_inj]
  exact positiveLaplacian_planeOrbitPotential hs hS z.im_pos

#print axioms positiveLaplacian_planeOrbitPotential
#print axioms quotientOrbitPotential_lift_contDiffOn
#print axioms positiveHyperbolicExpression_quotientOrbitPotential

end WP.V5.Spectral.PattersonSullivan
