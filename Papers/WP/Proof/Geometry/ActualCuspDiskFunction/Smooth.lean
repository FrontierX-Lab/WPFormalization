import Papers.WP.Proof.Geometry.ActualCuspDiskFunction.Function

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspDiskFunction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.PositiveCuspDisk WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- C1 regularity of the ORIGINAL quotient function in its actual positive
disk chart is proved using a genuine analytic exponential inverse germ.
No regularity at the missing point is assumed or asserted here. -/
theorem diskFunction_contDiffAt (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet) (w:ℂ) (hw:w≠0 ∧ ‖w‖<1):
    ContDiffAt ℝ 1 (diskFunction C j e he hes f) w:=by
  let z:=Function.Periodic.invQParam 1 w
  have hz:0<z.im:=Function.Periodic.im_invQParam_pos_of_norm_lt_one
    zero_lt_one hw.2 hw.1
  have hzw:Function.Periodic.qParam 1 z=w:=Function.Periodic.qParam_right_inv one_ne_zero hw.1
  obtain ⟨L,hLa,hLz,hLr⟩:=exists_analytic_q_inverse 1 one_ne_zero z
  rw [hzw] at hLa hLz hLr
  have hL:ContDiffAt ℝ 1 L w:=
    (hLa.contDiffAt:ContDiffAt ℂ 1 L w).restrict_scalars ℝ
  have hshift:ContDiffAt ℝ 1 (fun v:ℂ=>L v+(uniformHeight e:ℂ)*Complex.I) w:=
    hL.add contDiffAt_const
  have hp:0<(L w+(uniformHeight e:ℂ)*Complex.I).im:=by
    rw [hLz]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
      Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
    exact add_pos hz (uniform_height_pos e he)
  have hframe:ContDiffAt ℝ 1 (frameLift C.lift.group f (C.atlas.scaling j))
      (L w+(uniformHeight e:ℂ)*Complex.I):=
    (frameLift_contDiffOn C.lift.group f (C.atlas.scaling j) hf).contDiffAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hp)
  have hc:=hframe.comp w hshift
  have hpos:∀ᶠv in 𝓝 w,0<(L v).im:=hLa.continuousAt.eventually
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by rwa [hLz]))
  apply hc.congr_of_eventuallyEq
  filter_upwards [hLr,hpos] with v hv hpositive
  calc
    diskFunction C j e he hes f v=
        diskFunction C j e he hes f (expDisk (L v)):=congrArg _ hv.symm
    _=frameLift C.lift.group f (C.atlas.scaling j)
        (L v+(uniformHeight e:ℂ)*Complex.I):=
      diskFunction_exponential C j e he hes f (L v) hpositive.le

theorem diskFunction_contDiffOn (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet):
    ContDiffOn ℝ 1 (diskFunction C j e he hes f) {w:ℂ|w≠0 ∧ ‖w‖<1}:=by
  intro w hw
  exact (diskFunction_contDiffAt C j e he hes f hf w hw).contDiffWithinAt

end WP.V5.Spectral.CuspDiskFunction
