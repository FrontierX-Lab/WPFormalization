import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactProfileAnalytic
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.RadialCutoffDefect
import Papers.WP.Proof.Spectral.ActualCuspWeyl.RadialConjugation

/-! The explicit compact cusp source is the actual positive Laplacian
defect, and depends analytically on the genuine complex spectral parameter. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff MatrixGroups UpperHalfPlane BoundedContinuousFunction

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.FermiCollar (moebiusComplex)
open WP.V5.Spectral.FunnelModes (hyperbolic_laplacian_moebius)

variable (Γ : Subgroup SL(2,ℝ)) [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

/-- Pointwise scalar radial defect of the smooth incoming wave. -/
def incomingCuspRadialDefect (s : ℂ) (T y : ℝ) : ℂ :=
  (incomingCuspDefectConstant T y+s*incomingCuspDefectLinear T y)*complexLogHeightWave s y

/-- The explicit compact force on the same original quotient and cusp atlas. -/
def explicitActualCuspForce (s : ℂ) (T : ℝ) : ActualPDE.Surface Γ → ℂ :=
  cuspProfile Γ C j (incomingCuspRadialDefect s T)

/-- The explicit force is literally the defect of the original cutoff
incoming wave under the actual positive Laplace expression. -/
theorem explicit_actual_cusp_force_eq_defect (s : ℂ) {T : ℝ} (hT : C.height j < T) (z : ℍ) :
    ActualPDE.positiveHyperbolicExpression Γ (originalIncomingCuspWave Γ C j s T) z -
      s*(1-s)*originalIncomingCuspWave Γ C j s T (OrbitSurface.projection Γ z) =
        explicitActualCuspForce Γ C j s T (OrbitSurface.projection Γ z) := by
  let f := ActualPDE.zeroExtendedLift Γ (originalIncomingCuspWave Γ C j s T)
  let x : ℂ := z
  let b := incomingCuspRadialProfile s T
  let F := incomingCuspRadialDefect s T
  let τ := (C.height j+T)/2
  have hτ : C.height j < τ := by dsimp [τ]; linarith
  have hτT : τ < T := by dsimp [τ]; linarith
  have hZeroB (y : ℝ) (hy : y ≤ τ) : b y = 0 := incomingCuspRadialProfile_zero s (hy.trans hτT.le)
  have hZeroF (y : ℝ) (hy : y ≤ τ) : F y = 0 := by
    have h0 := incomingCuspDefect_coefficients_zero_outside (T := T) (y := y)
      (fun hI => (not_le_of_gt (hy.trans_lt hτT)) hI.1)
    simp [F,incomingCuspRadialDefect,h0.1,h0.2]
  have hFz (w : ℍ) : f (w : ℂ) = cuspProfileUpstairs Γ C j b w := by
    simp only [f,ActualPDE.zeroExtendedLift,dite_eq_left (show 0 < (w : ℂ).im from w.im_pos),
      originalIncomingCuspWave,cuspProfile_projection,b]
  have hTarget : explicitActualCuspForce Γ C j s T (OrbitSurface.projection Γ z) =
      cuspProfileUpstairs Γ C j F z := cuspProfile_projection Γ C j F z
  have hValue : f x = originalIncomingCuspWave Γ C j s T (OrbitSurface.projection Γ z) := by
    simp only [f,x,ActualPDE.zeroExtendedLift,dite_eq_left (show 0 < (z : ℂ).im from z.im_pos)]
  change -(((z.im^2 : ℝ) : ℂ))*Laplacian.laplacian f x -
    s*(1-s)*originalIncomingCuspWave Γ C j s T (OrbitSurface.projection Γ z) = _
  rw [←hValue,hTarget]
  by_cases h : ∃ q : CuspCosets Γ C j, C.height j < cuspCosetHeight Γ C j q z
  · obtain ⟨q,hq⟩ := h
    let A := Matrix.SpecialLinearGroup.mapGL ℝ ((C.scaling j)⁻¹ * ((q.out : Γ) : SL(2,ℝ)))
    let g (w : ℂ) := b w.im
    have hDet : 0 < A.val.det := by simp [A]
    have hQ (w : ℍ) : cuspCosetHeight Γ C j q w = (A • w : ℍ).im := by
      change ((C.scaling j)⁻¹ • ((q.out : Γ) : SL(2,ℝ)) • w).im =
        (((C.scaling j)⁻¹ * ((q.out : Γ) : SL(2,ℝ))) • w : ℍ).im
      rw [mul_smul]
    have hLocal : f =ᶠ[𝓝 x] g ∘ moebiusComplex A := by
      rw [show x = (z : ℂ) by rfl,←UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z,
        Filter.EventuallyEq,Filter.eventually_map]
      filter_upwards [eventually_cuspCosetHeight_below Γ C j hτ z] with w hw
      rw [hFz,cuspProfileUpstairs,tsum_eq_single q]
      · have hVA : moebiusComplex A (w : ℂ) = ((A • w : ℍ) : ℂ) := by simp [moebiusComplex]
        simp only [Function.comp_apply,g,hVA,hQ,UpperHalfPlane.coe_im]
      · intro r hr
        exact hZeroB _ (hw r (le_of_not_gt fun hR => hr (deep_cuspCosetHeight_unique Γ C j hR hq))).le
    have hB := incomingCuspRadialProfile_smooth s ((C.height_pos j).trans hT)
    have hG : ContDiff ℝ 2 g := (hB.of_le (by simp)).comp Complex.imCLM.contDiff
    have hMo := hyperbolic_laplacian_moebius A hDet g z hG.contDiffAt
    have hFsingle : cuspProfileUpstairs Γ C j F z = F (cuspCosetHeight Γ C j q z) := by
      apply tsum_eq_single q
      intro r hr
      apply hZeroF
      exact (le_of_not_gt fun hR => hr (deep_cuspCosetHeight_unique Γ C j hR hq)).trans hτ.le
    rw [(laplacian_congr_nhds hLocal).eq_of_nhds,hLocal.eq_of_nhds,hFsingle,hQ]
    have hX : moebiusComplex A x = ((A • z : ℍ) : ℂ) := by simp [x,moebiusComplex]
    have hLap : -(((z.im^2 : ℝ) : ℂ))*Laplacian.laplacian (g ∘ moebiusComplex A) x =
        -((((A • z : ℍ).im^2 : ℝ) : ℂ))*Laplacian.laplacian g ((A • z : ℍ) : ℂ) := by
      simpa only [Complex.real_smul,neg_mul] using congrArg Neg.neg hMo
    rw [hLap,Function.comp_apply,hX,WP.Analysis.laplacian_heightProfile
      (hB.of_le (by simp)).contDiffOn _ (A • z : ℍ).im_pos]
    exact radial_cutoff_defect_explicit s T (A • z : ℍ).im_pos
  · have hSh (q : CuspCosets Γ C j) : cuspCosetHeight Γ C j q z ≤ C.height j :=
      le_of_not_gt fun hq => h ⟨q,hq⟩
    have hLocal : f =ᶠ[𝓝 x] (fun _ : ℂ => 0) := by
      rw [show x = (z : ℂ) by rfl,←UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z,
        Filter.EventuallyEq,Filter.eventually_map]
      filter_upwards [eventually_cuspCosetHeight_below Γ C j hτ z] with w hw
      have hB (q : CuspCosets Γ C j) := hZeroB _ (hw q (hSh q)).le
      simp only [hFz,cuspProfileUpstairs,hB,tsum_zero]
    have hForce (q : CuspCosets Γ C j) := hZeroF _ ((hSh q).trans hτ.le)
    rw [(laplacian_congr_nhds hLocal).eq_of_nhds,hLocal.eq_of_nhds,laplacian_const]
    simp only [Pi.zero_apply,mul_zero,sub_zero,cuspProfileUpstairs,hForce,tsum_zero]

#print axioms explicit_actual_cusp_force_eq_defect

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
