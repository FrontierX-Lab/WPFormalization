import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.ClassCenter
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.OldWeight

/-! The complete old/center chart compatibility on the original filled
carrier for a quotient of arbitrary area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.V5.Spectral.FilledWeightCocycle
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.FilledCapWeight

private def widthQComplex (P : SL(2, ℝ)) (b : ℝ) (z : ℂ) : ℂ :=
  Function.Periodic.qParam |b| (mobiusComplex P⁻¹ z)

private theorem widthQComplex_derivative_norm_sq (P : SL(2, ℝ)) (b : ℝ) (z : ℍ) :
    ‖deriv (widthQComplex P b) (z : ℂ)‖^2 =
      ((2*Real.pi/|b|)^2*‖widthQComplex P b z‖^2)*‖deriv (mobiusComplex P⁻¹) (z : ℂ)‖^2 := by
  let a : ℂ := 2*(Real.pi:ℂ)*Complex.I / ((|b| : ℝ) : ℂ)
  have hq (u : ℂ) : HasDerivAt (Function.Periodic.qParam |b|) (a * Function.Periodic.qParam |b| u) u := by
    have hfun : Function.Periodic.qParam |b| = fun v : ℂ => Complex.exp (a * v) := by
      funext v
      unfold Function.Periodic.qParam a
      congr 1
      ring
    rw [hfun]
    simpa only [id_eq,one_mul,mul_comm] using ((hasDerivAt_id u).const_mul a).cexp
  have hm : DifferentiableAt ℂ (mobiusComplex P⁻¹) (z:ℂ) :=
    (UpperHalfPlane.analyticAt_smul (g:=Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) (by simp) z).differentiableAt
  have hd := (hq (mobiusComplex P⁻¹ z)).comp (z : ℂ) hm.hasDerivAt
  have hd' : deriv (widthQComplex P b) (z : ℂ) =
      a * widthQComplex P b z * deriv (mobiusComplex P⁻¹) (z : ℂ) := hd.deriv
  rw [hd']
  simp only [a,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_abs,
    Complex.norm_ofNat,Complex.norm_I,mul_one,abs_of_pos Real.pi_pos]
  ring

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

abbrev groupOldWeight : ℂ → ℝ := oldWeightFromFactor Γ (groupModifiedOldFactor Γ)

theorem groupOldWeight_positive (z : ℂ) (hz : 0 < z.im) : 0 < groupOldWeight Γ z :=
  div_pos (groupModifiedOldFactor_positive Γ _) (sq_pos_of_pos hz)

theorem groupOldWeight_smoothAt (z : ℂ) (hz : 0 < z.im) :
    ContDiffAt ℝ (⊤:ℕ∞) (groupOldWeight Γ) z := by
  have hu := (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiffAt_ofComplex hz)).of_le
    (show (⊤:ℕ∞) ≤ (ω:ℕ∞ω) by simp)
  have hp := (real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ (UpperHalfPlane.ofComplex z))).of_le
    (show (⊤:ℕ∞) ≤ (ω:ℕ∞ω) by simp)
  have hF := (groupModifiedOldFactor_smooth Γ _).comp z (hp.comp z hu)
  exact hF.contDiffAt.div (Complex.imCLM.contDiff.contDiffAt.pow 2) (pow_ne_zero _ hz.ne')

/-- The exact metric cocycle at all original old / parabolic chart overlaps.
The true width enters both the derivative and the stock metric. -/
theorem group_old_center_weight_cocycle (p : OrbitSurface Γ) (c : ParabolicCuspClass Γ) (z : ℂ)
    (hz : z ∈ ((oldFilledChart Γ p).symm.trans (centerFilledChart Γ c)).source) :
    groupOldWeight Γ z = centerWeight (centerFilledChart Γ c ((oldFilledChart Γ p).symm z)) *
      ‖deriv ((oldFilledChart Γ p).symm.trans (centerFilledChart Γ c)) z‖^2 := by
  change z ∈ (oldFilledChart Γ p).target ∧
    (oldFilledChart Γ p).symm z ∈ (centerFilledChart Γ c).source at hz
  have hp : z ∈ (chartAt ℂ p).target := by simpa only [oldFilledChart_target] using hz.1
  have hzPos := oldChart_target_im Γ p z hp
  let w := UpperHalfPlane.ofComplex z
  have hw : (w : ℂ) = z := congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hzPos)
  have hStock : oldPoint Γ (OrbitSurface.projection Γ w) ∈ (centerFilledChart Γ c).source := by
    simpa only [oldFilledChart_symm_apply,oldChart_inverse] using hz.2
  have hRegion := (oldPoint_mem_center_source_iff Γ c (OrbitSurface.projection Γ w)).mp hStock
  rw [range_classDiskMap,cuspClassRegionAt_representative] at hRegion
  obtain ⟨u,hu,huProj⟩ := hRegion
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ u w).mp huProj
  change (g : SL(2, ℝ)) • u = w at hg
  let P := (g : SL(2, ℝ)) * cuspClassFrame Γ c
  let b := cuspClassShift Γ c
  have hU : (g : SL(2, ℝ))⁻¹ • w = u := by rw [← hg,inv_smul_smul]
  have hFrame (v : ℍ) : (cuspClassFrame Γ c)⁻¹ • ((g : SL(2, ℝ))⁻¹ • v) = P⁻¹ • v := by
    rw [← mul_smul,mul_inv_rev]
  have hNear : ∀ᶠ v in 𝓝 z, (g : SL(2, ℝ))⁻¹ • UpperHalfPlane.ofComplex v ∈
      displacementRegion (cuspClassPrimitive Γ c).val fillCut := by
    have hCont : ContinuousAt (fun v : ℂ => (g : SL(2, ℝ))⁻¹ • UpperHalfPlane.ofComplex v) z :=
      (continuous_const_smul (g : SL(2, ℝ))⁻¹).continuousAt.comp
        ((UpperHalfPlane.contMDiffAt_ofComplex (n := (1:ℕ)) hzPos).continuousAt)
    have hx : (g : SL(2, ℝ))⁻¹ • UpperHalfPlane.ofComplex z ∈
        displacementRegion (cuspClassPrimitive Γ c).val fillCut := by
      change (g : SL(2, ℝ))⁻¹ • w ∈ _
      rwa [hU]
    exact hCont.eventually ((isOpen_displacementRegion _ _).mem_nhds hx)
  have hGerm : ((oldFilledChart Γ p).symm.trans (centerFilledChart Γ c) : ℂ → ℂ) =ᶠ[𝓝 z]
      widthQComplex P b := by
    filter_upwards [hNear] with v hv
    let t := UpperHalfPlane.ofComplex v
    have hProj : OrbitSurface.projection Γ ((g : SL(2, ℝ))⁻¹ • t) = OrbitSurface.projection Γ t :=
      OrbitSurface.projection_smul Γ g⁻¹ t
    have h := class_center_coordinate_projection Γ c ((g : SL(2, ℝ))⁻¹ • t) hv
    rw [hProj] at h
    simpa only [OpenPartialHomeomorph.coe_trans,Function.comp_def,oldFilledChart_symm_apply,
      oldChart_inverse,widthQComplex,mobiusComplex,upstairsCuspQ,hFrame,t] using h
  have hTensor := class_center_tensor_projection Γ c u hu
  dsimp only at hTensor
  have hQ : upstairsCuspQ (cuspClassFrame Γ c) b u = widthQComplex P b z := by
    change Function.Periodic.qParam |b| ((cuspClassFrame Γ c)⁻¹ • u : ℍ) =
      Function.Periodic.qParam |b| (P⁻¹ • w : ℍ)
    rw [← hU,hFrame]
  have hIm : ((cuspClassFrame Γ c)⁻¹ • u).im = (P⁻¹ • w).im := by
    rw [← hU,hFrame]
  change centerWeight (upstairsCuspQ (cuspClassFrame Γ c) b u) *
      ((2*Real.pi/|b|)^2*‖upstairsCuspQ (cuspClassFrame Γ c) b u‖^2) =
    groupModifiedOldFactor Γ (OrbitSurface.projection Γ u) / ((cuspClassFrame Γ c)⁻¹ • u).im^2 at hTensor
  rw [hQ,huProj,hIm] at hTensor
  have hM := congrArg (fun a : ℝ => groupModifiedOldFactor Γ (OrbitSurface.projection Γ w)*a)
    (mobius_hyperbolic_weight P⁻¹ w)
  have hOld : groupOldWeight Γ z =
      (groupModifiedOldFactor Γ (OrbitSurface.projection Γ w)/(P⁻¹ • w).im^2) *
        ‖deriv (mobiusComplex P⁻¹) z‖^2 := by
    have hIm : w.im = z.im := congrArg Complex.im hw
    change groupModifiedOldFactor Γ (OrbitSurface.projection Γ w)/z.im^2 = _
    simpa only [hw,hIm,div_eq_mul_inv,mul_assoc,one_mul] using hM
  have hValue : centerFilledChart Γ c ((oldFilledChart Γ p).symm z) = widthQComplex P b z :=
    hGerm.self_of_nhds
  rw [hValue,hGerm.deriv_eq,← hw,widthQComplex_derivative_norm_sq P b w,hw,hOld,← hTensor]
  ring

end WP.V5.Spectral.FilledWeightCocycle
