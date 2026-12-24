import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.OldWeight
import Papers.WP.Proof.Geometry.ActualFilledCapWeight.ActualCenter
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.CoordinateGerms

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.FilledCapWeight
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.SourceCuspFilling
open WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups Manifold
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- ONE actual phase identifies the entire original center coordinate
on its original upstairs horoball. It also carries the actual full tensor
identity, before any chart-transition or new metric is assumed. -/
theorem source_center_coordinate_upstairs (j : Fin C.atlas.count) :
    ∃c : ℂ, ‖c‖ = 1 ∧ ∀z : ℍ,
      uniformHeight fillCut < ((C.atlas.scaling j)⁻¹ • z).im →
      centerFilledChart C.lift.group (sourceCuspEquiv C j)
        (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z)) =
          upstairsCuspQ (C.atlas.scaling j) 1 z*c ∧
      centerWeight (upstairsCuspQ (C.atlas.scaling j) 1 z*c)*
        ((2*Real.pi)^2*‖upstairsCuspQ (C.atlas.scaling j) 1 z*c‖^2) =
        oldModifiedFactor C (OrbitSurface.projection C.lift.group z)/
          (((C.atlas.scaling j)⁻¹ • z).im)^2 := by
  obtain ⟨c,hc,hgraph⟩ := actual_full_stock_center_weight C j
  refine ⟨c,hc,?_⟩
  intro z hz
  let w : ℍ := (C.atlas.scaling j)⁻¹ • z
  let Y := uniformHeight normInnerCut
  let theta := w.re
  let u := w.im-Y
  have huY : Y+u = w.im := by dsimp only [u];ring
  have hpos : 0 < Y+u := by rw [huY];exact w.im_pos
  have hraw : physicalPoint Y (theta,u) = w := by
    rw [physicalPoint_upperPoint _ _ hpos]
    apply UpperHalfPlane.ext
    change (theta:ℂ)+((Y+u:ℝ):ℂ)*Complex.I = (w:ℂ)
    rw [huY]
    exact Complex.re_add_im (w:ℂ)
  have hframed : C.atlas.scaling j • physicalPoint Y (theta,u) = z := by
    rw [hraw]
    exact smul_inv_smul _ z
  have hphysical : projectedPhysical C j Y (theta,u) = OrbitSurface.projection C.lift.group z :=
    congrArg (OrbitSurface.projection C.lift.group) hframed
  have hu : uniformHeight fillCut < uniformHeight normInnerCut+u := by
    change uniformHeight fillCut < Y+u
    rw [huY]
    exact hz
  obtain ⟨v,hv,hpoint,hmetric⟩ := hgraph theta u hu
  have hq : upstairsCuspQ (C.atlas.scaling j) 1 z = (capRadius:ℂ)*expPhysical (theta,u) := by
    rw [←hframed,expPhysical_upstairs_dictionary _ Y (theta,u) hpos,
      WP.V5.Spectral.PositiveCuspDisk.physical_cut_radius normInnerCut normInnerCut_pos]
  have hcoord : centerFilledChart C.lift.group (sourceCuspEquiv C j)
      (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z)) = v.val := by
    rw [←hphysical,hpoint,centerFilledChart_on_disk]
  refine ⟨hcoord.trans (hv.trans (congrArg (fun a : ℂ => a*c) hq.symm)),?_⟩
  rw [show upstairsCuspQ (C.atlas.scaling j) 1 z*c = v.val from
    (congrArg (fun a : ℂ => a*c) hq).trans hv.symm]
  rw [hmetric,hphysical]
  change oldModifiedFactor C (OrbitSurface.projection C.lift.group z)/(Y+u)^2 =
    oldModifiedFactor C (OrbitSurface.projection C.lift.group z)/w.im^2
  rw [huY]
/-- The SAME phase and original coefficient hold on every actual deck
translate of the source horoball. No new cusp marking is selected. -/
theorem source_center_coordinate_all_decks (j : Fin C.atlas.count) :
    ∃c : ℂ, ‖c‖ = 1 ∧ ∀(gamma : C.lift.group)(z : ℍ),
      let P : SL(2,ℝ) := (gamma:SL(2,ℝ))*C.atlas.scaling j
      uniformHeight fillCut < (P⁻¹ • z).im →
      centerFilledChart C.lift.group (sourceCuspEquiv C j)
        (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z)) = upstairsCuspQ P 1 z*c ∧
      centerWeight (upstairsCuspQ P 1 z*c)*((2*Real.pi)^2*‖upstairsCuspQ P 1 z*c‖^2) =
        oldModifiedFactor C (OrbitSurface.projection C.lift.group z)/(P⁻¹ • z).im^2 := by
  obtain ⟨c,hc,hsource⟩ := source_center_coordinate_upstairs C j
  refine ⟨c,hc,?_⟩
  intro gamma z P hz
  let x : ℍ := (gamma⁻¹: C.lift.group) • z
  have hframe : (C.atlas.scaling j)⁻¹ • x = P⁻¹ • z := by
    change (C.atlas.scaling j)⁻¹ • ((gamma:SL(2,ℝ))⁻¹ • z) = P⁻¹ • z
    rw [←mul_smul,←mul_inv_rev]
  have hproj : OrbitSurface.projection C.lift.group x = OrbitSurface.projection C.lift.group z :=
    OrbitSurface.projection_smul C.lift.group (gamma⁻¹) z
  have hh := hsource x (by rwa [hframe])
  have hq : upstairsCuspQ (C.atlas.scaling j) 1 x = upstairsCuspQ P 1 z := by
    unfold upstairsCuspQ
    rw [hframe]
  simpa only [hproj,hframe,hq] using hh
end WP.V5.Spectral.FilledWeightCocycle
