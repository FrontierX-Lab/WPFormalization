import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.CenterUpstairs
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.QDerivative
import Papers.WP.Proof.Geometry.ActualIdealTruncation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicDirichlet
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.FilledCapWeight
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.SourceCuspFilling Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Any original old point in an original stock center chart has an
ACTUAL deck-translated source frame, with the correct original height. -/
lemma actual_frame_of_center_source (j : Fin C.atlas.count) (z : ℍ)
    (hz : oldPoint C.lift.group (OrbitSurface.projection C.lift.group z) ∈
      (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source) :
    ∃gamma : C.lift.group,
      uniformHeight fillCut < ((((gamma:SL(2,ℝ))*C.atlas.scaling j)⁻¹) • z).im := by
  have hregion := (oldPoint_mem_center_source_iff C.lift.group (sourceCuspEquiv C j)
    (OrbitSurface.projection C.lift.group z)).mp hz
  rw [range_classDiskMap,sourceCuspEquiv_region] at hregion
  obtain ⟨y,hy,hproj⟩ := hregion
  obtain ⟨gamma,hgamma⟩ := (OrbitSurface.projection_eq_iff C.lift.group y z).mp hproj
  change (gamma:SL(2,ℝ)) • y = z at hgamma
  have hyheight : uniformHeight fillCut < ((C.atlas.scaling j)⁻¹ • y).im := by
    have h := (mem_displacementRegion_iff_actual_height (C.atlas.scaling j) (C.atlas.generator j)
      1 fillCut fillCut_pos (generator_signed_frame C j) y).mp hy
    simpa only [actualHorocycleHeight,abs_one,one_div,uniformHeight] using h
  refine ⟨gamma,?_⟩
  rw [←hgamma,mul_inv_rev,mul_smul,inv_smul_smul]
  exact hyheight

private lemma old_weight_from_center_metric (P : SL(2,ℝ)) (c : ℂ) (hc : ‖c‖ = 1) (z : ℍ)
    (hmetric : centerWeight (upstairsCuspQ P 1 z*c)*
      ((2*Real.pi)^2*‖upstairsCuspQ P 1 z*c‖^2) =
      oldModifiedFactor C (OrbitSurface.projection C.lift.group z)/(P⁻¹ • z).im^2) :
    oldWeight C (z:ℂ) = centerWeight (phaseQComplex P c (z:ℂ))*
      ‖deriv (phaseQComplex P c) (z:ℂ)‖^2 := by
  have hm := congrArg (fun a : ℝ => oldModifiedFactor C (OrbitSurface.projection C.lift.group z)*a)
    (mobius_hyperbolic_weight P⁻¹ z)
  rw [phaseQComplex_derivative_norm_sq P c hc z,qComplex_upstairs,phaseQComplex,qComplex_upstairs]
  calc
    _ = (oldModifiedFactor C (OrbitSurface.projection C.lift.group z)/(P⁻¹ • z).im^2)*
        ‖deriv (mobiusComplex P⁻¹) (z:ℂ)‖^2 := by
      simpa only [oldWeight,UpperHalfPlane.ofComplex_apply,UpperHalfPlane.coe_im,div_eq_mul_inv,one_mul,mul_assoc] using hm
    _ = _ := by rw [←hmetric];ring
/-- The FULL original old-to-center overlap satisfies the actual metric
cocycle. Both physical q and Moebius Jacobians are proved, with the same
source phase and original full cap-plus-collar factor. -/
theorem old_center_weight_cocycle (p : OrbitSurface C.lift.group)
    (j : Fin C.atlas.count) (z : ℂ)
    (hz : z ∈ ((oldFilledChart C.lift.group p).symm.trans
      (centerFilledChart C.lift.group (sourceCuspEquiv C j))).source) :
    oldWeight C z = centerWeight ((centerFilledChart C.lift.group (sourceCuspEquiv C j))
      ((oldFilledChart C.lift.group p).symm z))*
      ‖deriv ((oldFilledChart C.lift.group p).symm.trans
        (centerFilledChart C.lift.group (sourceCuspEquiv C j))) z‖^2 := by
  change z ∈ (oldFilledChart C.lift.group p).target ∧
    (oldFilledChart C.lift.group p).symm z ∈
      (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source at hz
  have hp : z ∈ (chartAt ℂ p).target := by
    simpa only [oldFilledChart_target] using hz.1
  have hzpos := oldChart_target_im C.lift.group p z hp
  let w := UpperHalfPlane.ofComplex z
  have hcoe : (w:ℂ) = z := congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hzpos)
  have hstock : oldPoint C.lift.group (OrbitSurface.projection C.lift.group w) ∈
      (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source := by
    simpa only [oldFilledChart_symm_apply,oldChart_inverse] using hz.2
  obtain ⟨gamma,hframe⟩ := actual_frame_of_center_source C j w hstock
  let P : SL(2,ℝ) := (gamma:SL(2,ℝ))*C.atlas.scaling j
  obtain ⟨c,hc,hsource⟩ := source_center_coordinate_all_decks C j
  have hnearUpper : ∀ᶠ v in 𝓝 w, uniformHeight fillCut < (P⁻¹ • v).im :=
    (UpperHalfPlane.continuous_im.comp (continuous_const_smul P⁻¹)).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hframe)
  have hnear : ∀ᶠ v in 𝓝 z, uniformHeight fillCut < (P⁻¹ • UpperHalfPlane.ofComplex v).im :=
    (UpperHalfPlane.contMDiffAt_ofComplex (n := (1:ℕ)) hzpos).continuousAt.eventually hnearUpper
  have htransition : ((oldFilledChart C.lift.group p).symm.trans
      (centerFilledChart C.lift.group (sourceCuspEquiv C j)) : ℂ → ℂ) =ᶠ[𝓝 z] phaseQComplex P c := by
    filter_upwards [hnear] with v hv
    have hh := (hsource gamma (UpperHalfPlane.ofComplex v) hv).1
    simpa only [OpenPartialHomeomorph.coe_trans,Function.comp_apply,oldFilledChart_symm_apply,
      oldChart_inverse,phaseQComplex,qComplex,expDisk,mobiusComplex,upstairsCuspQ,abs_one] using hh
  have hweight := old_weight_from_center_metric C P c hc w (hsource gamma w hframe).2
  have hweightZ : oldWeight C z = centerWeight (phaseQComplex P c z)*‖deriv (phaseQComplex P c) z‖^2 := by
    simpa only [hcoe] using hweight
  have hvalue : centerFilledChart C.lift.group (sourceCuspEquiv C j)
      ((oldFilledChart C.lift.group p).symm z) = phaseQComplex P c z := htransition.self_of_nhds
  rw [hvalue,htransition.deriv_eq]
  exact hweightZ
end WP.V5.Spectral.FilledWeightCocycle
