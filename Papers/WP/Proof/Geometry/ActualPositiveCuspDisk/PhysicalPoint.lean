import Papers.WP.Proof.Geometry.ActualPositiveCuspDisk.Conjugation
import Papers.WP.Proof.Geometry.ActualCuspPhysicalArea.Projection

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.PositiveCuspDisk
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspDisk
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

lemma actual_cylinder_physical (Γ:Subgroup SL(2,ℝ)) (gamma:Γ) (P:SL(2,ℝ))
    (q:ℝ) (hform:inFrame P gamma=unipotent q ∨ inFrame P gamma= -unipotent q)
    (theta y:ℝ) (hy:0<y):
    actualCylinderInclusion Γ gamma P q hform ((theta:AddCircle q),Real.log y)=
      OrbitSurface.projection Γ (P • Cusps.upperPoint theta ⟨y,hy⟩):=by
  let z:=P • Cusps.upperPoint theta ⟨y,hy⟩
  have hc:cuspCoordinates P z=(theta,Real.log y):=by
    simp [cuspCoordinates,z,horizontalCoordinates,Cusps.upperPoint]
  have hh:=parabolicQuotientHomeomorph_projection P gamma q hform z
  rw [hc] at hh
  change cuspInclusion Γ gamma ((parabolicQuotientHomeomorph P gamma q hform).symm
    ((theta:AddCircle q),Real.log y))=_
  rw [←hh,Homeomorph.symm_apply_apply,cuspInclusion_projection]

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Exact all-point dictionary between the frozen CLOSED cusp chart and
newer physical-area chart. In particular the physical sign is +theta. -/
theorem actual_closed_cusp_point_physical (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (theta:ℝ) (u:Ici (0:ℝ)):
    (actualCuspPoint C j e he hes (theta:AddCircle (1:ℝ)) u).val=
      projectedPhysical C j (uniformHeight e) (theta,u.val):=by
  have hp:0<uniformHeight e+u.val:=by exact add_pos_of_pos_of_nonneg (uniform_height_pos e he) u.property
  change actualCylinderInclusion C.lift.group (C.atlas.generator j) (C.atlas.scaling j) 1
    (generator_signed_frame C j) ((theta:AddCircle (1:ℝ)),Real.log (uniformHeight e+u.val))=_
  rw [actual_cylinder_physical C.lift.group (C.atlas.generator j) (C.atlas.scaling j) 1
    (generator_signed_frame C j) theta (uniformHeight e+u.val) hp]
  exact congrArg (fun z:ℍ=>OrbitSurface.projection C.lift.group (C.atlas.scaling j • z))
    (physicalPoint_upperPoint (uniformHeight e) (theta,u.val) hp).symm

/-- Explicit positive-angle real cusp chart on the SAME original source.
This definition changes neither the carrier nor its existing analytic atlas. -/
def actualPositiveCuspDisk (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4):
    closure (cuspRegion C.lift.group e (C.atlas.generator j)) ≃ₜ
      WP.Topology.PlanarPolarCylinder.PuncturedDisk:=
  (actualClosedCuspDisk C j e he hes).trans conjugateDisk

theorem actual_positive_disk_coordinate (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (theta:ℝ) (u:Ici (0:ℝ)):
    (actualPositiveCuspDisk C j e he hes (actualCuspPoint C j e he hes (theta:AddCircle (1:ℝ)) u)).val=
      (Real.exp (-2*Real.pi*u.val):ℂ)*Complex.exp ((2*Real.pi*theta:ℝ)*Complex.I):=by
  change (conjugateDisk (actualClosedCuspDisk C j e he hes
    (actualCuspPoint C j e he hes (theta:AddCircle (1:ℝ)) u))).val=_
  rw [actual_disk_coordinate]
  exact positive_polar_coordinate theta u

end WP.V5.Spectral.PositiveCuspDisk
