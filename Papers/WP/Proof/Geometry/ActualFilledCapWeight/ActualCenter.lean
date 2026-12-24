import Papers.WP.Proof.Geometry.ActualFilledCapWeight.Physical
import Papers.WP.Proof.Geometry.ActualCuspCenterTransition.ClosedSource

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.FilledCapWeight
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspCenterTransition WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Spectral.PositiveCuspDisk WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.SourceCuspFilling
open WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups

lemma stock_height_gt_quarter : uniformHeight (1/4:ℝ) < uniformHeight fillCut := by
  have hp : 0 < 2*Real.sinh fillCut := by positivity [Real.sinh_pos_iff.mpr fillCut_pos]
  have hl : 2*Real.sinh fillCut < 2*Real.sinh (1/4:ℝ) :=
    mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr (by norm_num [fillCut])) (by norm_num)
  exact one_div_lt_one_div_of_lt hp hl

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- ONE actual unit phase before all physical points of the ENTIRE original
stock center chart, including the old exterior part of the modified waist.
The original chart's coefficient agrees with the FULL old-part tensor
through its actual physical Jacobian. No new chart/metric law is a premise. -/
theorem actual_full_stock_center_weight (j : Fin C.atlas.count) :
    ∃c : ℂ, ‖c‖ = 1 ∧ ∀theta u : ℝ,
      uniformHeight fillCut < uniformHeight normInnerCut+u →
      ∃v : FillDisk,
        v.val = (capRadius:ℂ)*expPhysical (theta,u)*c ∧
        oldPoint C.lift.group (projectedPhysical C j (uniformHeight normInnerCut) (theta,u)) =
          centerChart C.lift.group (sourceCuspEquiv C j) v ∧
        centerWeight v.val*((2*Real.pi)^2*‖v.val‖^2) =
          oldModifiedFactor C (projectedPhysical C j (uniformHeight normInnerCut) (theta,u)) /
            (uniformHeight normInnerCut+u)^2 := by
  obtain ⟨c,hc,hgraph⟩ := actual_source_filled_center_graph C j fillCut fillCut_pos le_rfl
  refine ⟨c,hc,?_⟩
  intro theta u hu
  let Y := uniformHeight normInnerCut
  have hpos : 0 < Y+u := (uniform_height_pos fillCut fillCut_pos).trans hu
  let P := C.atlas.scaling j
  let gamma := C.atlas.generator j
  let z := P • physicalPoint Y (theta,u)
  have hq : upstairsCuspQ P 1 z = (capRadius:ℂ)*expPhysical (theta,u) := by
    rw [expPhysical_upstairs_dictionary P Y (theta,u) hpos,physical_cut_radius normInnerCut normInnerCut_pos]
  have hnorm : ‖upstairsCuspQ P 1 z‖ < cuspDiskRadius fillCut := by
    rw [hq,norm_mul,Complex.norm_real,Real.norm_of_nonneg capRadius_positive.le,expPhysical_norm]
    change capRadius*Real.exp (-2*Real.pi*u) < cuspDiskRadius fillCut
    rw [show capRadius = Real.exp (-2*Real.pi*Y) from (physical_cut_radius normInnerCut normInnerCut_pos).symm,
      ←physical_cut_radius fillCut fillCut_pos,←Real.exp_add]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hcyc : OrbitSurface.projection (Subgroup.zpowers (gamma:SL(2,ℝ))) z ∈ cyclicCusp gamma fillCut := by
    apply (cyclicCusp_iff_disk_radius P gamma 1 (generator_signed_frame C j) one_ne_zero fillCut fillCut_pos _).mpr
    rw [parabolicDiskHomeomorph_projection]
    exact hnorm
  have hz : z ∈ displacementRegion gamma fillCut := (projection_mem_cyclicCusp gamma fillCut z).mp hcyc
  let w := cyclicCuspDiskHomeomorph P gamma 1 (generator_signed_frame C j) one_ne_zero fillCut fillCut_pos
    ⟨OrbitSurface.projection (Subgroup.zpowers (gamma:SL(2,ℝ))) z,hcyc⟩
  have hw : w.val = (capRadius:ℂ)*expPhysical (theta,u) :=
    (cyclicCuspDiskHomeomorph_projection P gamma 1 (generator_signed_frame C j) one_ne_zero
      fillCut fillCut_pos z hz).trans hq
  obtain ⟨v,hv,hpoint⟩ := hgraph w
  have hvphysical : v.val = (capRadius:ℂ)*expPhysical (theta,u)*c := hv.trans (congrArg (fun t : ℂ => t*c) hw)
  refine ⟨v,hvphysical,?_,?_⟩
  · have hinc : cuspDiskInclusion C.lift.group gamma P 1 (generator_signed_frame C j) one_ne_zero
        fillCut fillCut_pos w = OrbitSurface.projection C.lift.group z :=
      cuspDiskInclusion_projection C.lift.group gamma P 1 (generator_signed_frame C j) one_ne_zero
        fillCut fillCut_pos z hz
    exact (congrArg (oldPoint C.lift.group) hinc).symm.trans hpoint
  · rw [hvphysical,centerWeight_physical_pullback c hc,
      oldModifiedFactor_physical_point C j theta u (stock_height_gt_quarter.trans hu)]
    dsimp only [Y] at hpos
    field_simp [hpos.ne']
end WP.V5.Spectral.FilledCapWeight
