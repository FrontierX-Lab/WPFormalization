import Papers.WP.Proof.Geometry.ActualCuspDiskFunction.Smooth
import Papers.WP.Proof.Geometry.ActualCuspDiskFunction.Measurable

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspDiskFunction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.PositiveCuspDisk WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Spectral.CuspRadialEnergy WP.V5.Stage1.FermiCollar
open WP.V5.Task2.CriticalMoving Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Exact SAME original quotient gradient, in the positive source disk.
Both real directions and the complete positive Jacobian are retained. -/
theorem diskFunction_energy_physical (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet) (p:ℝ×ℝ) (hp:0<p.2):
    ((2*Real.pi)^2*‖expPhysical p‖^2)*
        euclideanEnergy (diskFunction C j e he hes f) (expPhysical p)=
      (1/(uniformHeight e+p.2)^2)*complexSurfaceGradientDensity C.lift.group f hf
        (projectedPhysical C j (uniformHeight e) p):=by
  let z:=Complex.measurableEquivRealProd.symm p
  let F:=diskFunction C j e he hes f
  let g:=frameLift C.lift.group f (C.atlas.scaling j)
  let Y:=uniformHeight e
  have hz:0<z.im:=hp
  have hcoord:z+(Y:ℂ)*Complex.I=physicalCoordinate Y p:=by
    apply Complex.ext <;> simp [z,physicalCoordinate]
    ring
  have hheight:0<Y+p.2:=add_pos (uniform_height_pos e he) hp
  have hge:ContDiffAt ℝ 1 g (z+(Y:ℂ)*Complex.I):=by
    rw [hcoord]
    exact (frameLift_contDiffOn C.lift.group f (C.atlas.scaling j) hf).contDiffAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by
        simpa [physicalCoordinate] using hheight))
  have hgerm:(F ∘ expDisk)=ᶠ[𝓝 z](fun v:ℂ=>g (v+(Y:ℂ)*Complex.I)):=by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with v hv
    exact diskFunction_exponential C j e he hes f v hv.le
  have hd:=hge.differentiableAt (by norm_num) |>.hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const ((Y:ℂ)*Complex.I))
  change HasFDerivAt (fun v:ℂ=>g (v+(Y:ℂ)*Complex.I)) _ z at hd
  have hw:expDisk z≠0 ∧ ‖expDisk z‖<1:=by
    refine ⟨expDisk_ne_zero z,?_⟩
    rw [expDisk_norm,Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hz
  have hF:=diskFunction_contDiffAt C j e he hes f hf (expDisk z) hw
  have hq:=expDisk_energy F z (hF.differentiableAt (by norm_num))
  have hg:euclideanEnergy (F ∘ expDisk) z=euclideanEnergy g (physicalCoordinate Y p):=by
    unfold euclideanEnergy
    rw [hgerm.fderiv_eq,hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,hcoord]
  have hphys:=physical_frame_energy C.lift.group f (C.atlas.scaling j) Y p hheight hf
  change (Y+p.2)^2*euclideanEnergy g (physicalCoordinate Y p)=_ at hphys
  change ((2*Real.pi)^2*‖expDisk z‖^2)*euclideanEnergy F (expDisk z)=_
  rw [←hq,hg]
  change euclideanEnergy g (physicalCoordinate Y p)=
    (1/(Y+p.2)^2)*complexSurfaceGradientDensity C.lift.group f hf
      (OrbitSurface.projection C.lift.group (C.atlas.scaling j • physicalPoint Y p))
  rw [←hphys]
  field_simp [hheight.ne']

/-- Complete local Dirichlet equality with the ORIGINAL actual cusp,
proved through both Jacobians and its existing quotient area dictionary. -/
theorem actual_cusp_disk_dirichlet (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet):
    (∫⁻w in {w:ℂ|w≠0 ∧ ‖w‖<1},
      ENNReal.ofReal (euclideanEnergy (diskFunction C j e he hes f) w))=
    ∫⁻x in cuspRegion C.lift.group e (C.atlas.generator j),
      ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
        ∂OrbitSurface.area C.lift.group:=by
  have hs:parameterStrip e (uniformHeight e)={p:ℝ×ℝ|p.1∈Ico (0:ℝ) 1 ∧ 0<p.2}:=by
    ext p
    change (p.1∈Ico (0:ℝ) 1 ∧ uniformHeight e<uniformHeight e+p.2)↔
      (p.1∈Ico (0:ℝ) 1 ∧ 0<p.2)
    simp only [lt_add_iff_pos_right]
  have hsm:=parameterStrip_measurable e (uniformHeight e)
  have hi:expPhysical '' parameterStrip e (uniformHeight e)={w:ℂ|w≠0 ∧ ‖w‖<1}:=by
    rw [hs,expPhysical_image_positive_strip]
  have hj:=expPhysical_lintegral_image hsm (fun _ hp=>hp.1)
    (fun w=>ENNReal.ofReal (euclideanEnergy (diskFunction C j e he hes f) w))
  rw [hi] at hj
  rw [hj,actual_cusp_lintegral C j e he hes.le (uniformHeight e) _
    ((continuous_complexSurfaceGradientDensity C.lift.group f hf).measurable.ennreal_ofReal)]
  apply setLIntegral_congr_fun hsm
  intro p hp
  have hpos:0<p.2:=by have hh:=hp.2;linarith
  dsimp only
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    diskFunction_energy_physical C j e he hes f hf p hpos]

/-- ALL actual filled cusps share ONE original gradient budget. The
complete cusp count does not multiply the energy in the comparison. -/
theorem all_cusp_disk_dirichlet (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet):
    (∑j:Fin C.atlas.count,∫⁻w in {w:ℂ|w≠0 ∧ ‖w‖<1},
      ENNReal.ofReal (euclideanEnergy (diskFunction C j e he hes f) w))≤
    ∫⁻x,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
      ∂OrbitSurface.area C.lift.group:=by
  calc
    _=∑j:Fin C.atlas.count,∫⁻x in cuspRegion C.lift.group e (C.atlas.generator j),
        ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
          ∂OrbitSurface.area C.lift.group:=
      Finset.sum_congr rfl (fun j _=>actual_cusp_disk_dirichlet C j e he hes f hf)
    _≤_:=WP.V5.Spectral.CuspAngularNorm.source_cusp_sum_lintegral_le C e he hes.le _

end WP.V5.Spectral.CuspDiskFunction
