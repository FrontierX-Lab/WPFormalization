import Papers.WP.Proof.Geometry.ActualCuspCenterTransition.FilledGraph
import Papers.WP.Proof.Geometry.ActualPositiveCuspDisk.ActualInverse
import Papers.WP.Proof.Geometry.ActualCuspEuclideanArea.MetricArea

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspCenterTransition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.PositiveCuspDisk WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspDisk
open WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- ONE complex unit phase before ALL physical cuts/angles/heights. The
complete actual closed waist and every positive tail point agree with the
SOLE original filled class chart, in the corrected positive orientation. -/
theorem actual_closed_source_center_graph (j:Fin C.atlas.count):
    ∃c:ℂ,‖c‖=1 ∧ ∀(d:ℝ)(hd:0<d)(hdfill:d<fillCut)(theta:ℝ)(u:Ici (0:ℝ)),
      ∃v:FillDisk,v.val=(cuspDiskRadius d:ℂ)*expPhysical (theta,u.val)*c ∧
      oldPoint C.lift.group
        (actualCuspPoint C j d hd (hdfill.trans (by norm_num [fillCut]))
          (theta:AddCircle (1:ℝ)) u).val=
        centerChart C.lift.group (sourceCuspEquiv C j) v:=by
  obtain ⟨c,hc,hgraph⟩:=actual_source_filled_center_graph C j fillCut fillCut_pos le_rfl
  refine ⟨c,hc,?_⟩
  intro d hd hdfill theta u
  let P:=C.atlas.scaling j
  let gamma:=C.atlas.generator j
  let z:=P • physicalPoint (uniformHeight d) (theta,u.val)
  have hq:upstairsCuspQ P 1 z=(cuspDiskRadius d:ℂ)*expPhysical (theta,u.val):=by
    rw [expPhysical_upstairs_dictionary P (uniformHeight d) (theta,u.val)
      (add_pos_of_pos_of_nonneg (uniform_height_pos d hd) u.property),physical_cut_radius d hd]
  have hunit:‖expPhysical (theta,u.val)‖≤1:=by
    rw [expPhysical_norm,Real.exp_le_one_iff]
    have hu:0≤u.val:=u.property
    nlinarith [Real.pi_pos]
  have hnorm:‖upstairsCuspQ P 1 z‖<cuspDiskRadius fillCut:=by
    rw [hq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (cuspDiskRadius_pos d).le]
    calc
      _≤cuspDiskRadius d*1:=mul_le_mul_of_nonneg_left hunit (cuspDiskRadius_pos d).le
      _=cuspDiskRadius d:=mul_one _
      _<cuspDiskRadius fillCut:=cuspDiskRadius_strictMono hd hdfill
  have hcyc:OrbitSurface.projection (Subgroup.zpowers (gamma:SL(2,ℝ))) z∈
      cyclicCusp gamma fillCut:=by
    apply (cyclicCusp_iff_disk_radius P gamma 1 (generator_signed_frame C j) one_ne_zero
      fillCut fillCut_pos _).mpr
    rw [parabolicDiskHomeomorph_projection]
    exact hnorm
  have hz:z∈displacementRegion gamma fillCut:=(projection_mem_cyclicCusp gamma fillCut z).mp hcyc
  let w:=cyclicCuspDiskHomeomorph P gamma 1 (generator_signed_frame C j) one_ne_zero fillCut fillCut_pos
    ⟨OrbitSurface.projection (Subgroup.zpowers (gamma:SL(2,ℝ))) z,hcyc⟩
  have hw:w.val=(cuspDiskRadius d:ℂ)*expPhysical (theta,u.val):=
    (cyclicCuspDiskHomeomorph_projection P gamma 1 (generator_signed_frame C j) one_ne_zero
      fillCut fillCut_pos z hz).trans hq
  obtain ⟨v,hv,hpoint⟩:=hgraph w
  refine ⟨v,?_,?_⟩
  · exact hv.trans (congrArg (fun x:ℂ=>x*c) hw)
  · have hinc:cuspDiskInclusion C.lift.group gamma P 1 (generator_signed_frame C j) one_ne_zero
        fillCut fillCut_pos w=OrbitSurface.projection C.lift.group z:=
      cuspDiskInclusion_projection C.lift.group gamma P 1 (generator_signed_frame C j) one_ne_zero
        fillCut fillCut_pos z hz
    rw [actual_closed_cusp_point_physical]
    change oldPoint C.lift.group (OrbitSurface.projection C.lift.group z)=_
    rw [←hinc]
    exact hpoint

end WP.V5.Spectral.CuspCenterTransition
