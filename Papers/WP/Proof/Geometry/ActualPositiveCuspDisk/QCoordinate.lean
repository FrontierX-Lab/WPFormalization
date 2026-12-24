import Papers.WP.Proof.Geometry.ActualPositiveCuspDisk.PhysicalPoint
import Papers.WP.Proof.Geometry.ActualCuspRadialEnergy.Pointwise
import Papers.WP.Proof.Local.ConformalWitness.CuspPuncturedDisk.AnalyticCoordinate

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.PositiveCuspDisk
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.CuspRadialEnergy WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspDisk
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

/-- The standard HOLomorphic q-parameter has positive physical angle and
the genuine old cut radius. This is an equality, not a sign convention. -/
lemma physical_qparam (Y theta u:ℝ):
    Function.Periodic.qParam 1 ((theta:ℂ)+((Y+u:ℝ):ℂ)*Complex.I)=
      (Real.exp (-2*Real.pi*Y):ℂ)*
        ((Real.exp (-2*Real.pi*u):ℂ)*Complex.exp ((2*Real.pi*theta:ℝ)*Complex.I)):=by
  unfold Function.Periodic.qParam
  simp only [Complex.ofReal_one]
  have he:(2*(Real.pi:ℂ)*Complex.I*((theta:ℂ)+((Y+u:ℝ):ℂ)*Complex.I)/(1:ℂ))=
      ((-2*Real.pi*Y:ℝ):ℂ)+(((-2*Real.pi*u:ℝ):ℂ)+((2*Real.pi*theta:ℝ):ℂ)*Complex.I):=by
    apply Complex.ext <;> simp
    ring
  rw [he,Complex.exp_add,Complex.exp_add,←Complex.ofReal_exp,←Complex.ofReal_exp]

/-- Genuine SAME SL frame and actual upper half-plane point. The source q
coordinate is used verbatim, including the absolute period normalization. -/
lemma upstairs_physical_qparam (P:SL(2,ℝ)) (Y theta u:ℝ) (hp:0<Y+u):
    upstairsCuspQ P 1 (P • physicalPoint Y (theta,u))=
      (Real.exp (-2*Real.pi*Y):ℂ)*
        ((Real.exp (-2*Real.pi*u):ℂ)*Complex.exp ((2*Real.pi*theta:ℝ)*Complex.I)):=by
  unfold upstairsCuspQ
  rw [inv_smul_smul,abs_one,physicalPoint_coordinate Y (theta,u) hp]
  exact physical_qparam Y theta u

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- The positive disk chart is EXACTLY the old analytic q-coordinate after
scaling by its true physical cut radius. Thus later same-omega transport
can consume the existing analytic germs, rather than a bare C0 circle map. -/
theorem actual_positive_disk_q_dictionary (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (theta:ℝ) (u:Ici (0:ℝ)):
    (Real.exp (-2*Real.pi*uniformHeight e):ℂ)*
      (actualPositiveCuspDisk C j e he hes
        (actualCuspPoint C j e he hes (theta:AddCircle (1:ℝ)) u)).val=
      upstairsCuspQ (C.atlas.scaling j) 1
        (C.atlas.scaling j • physicalPoint (uniformHeight e) (theta,u.val)):=by
  rw [actual_positive_disk_coordinate]
  exact (upstairs_physical_qparam (C.atlas.scaling j) (uniformHeight e) theta u.val
    (add_pos_of_pos_of_nonneg (uniform_height_pos e he) u.property)).symm

end WP.V5.Spectral.PositiveCuspDisk
