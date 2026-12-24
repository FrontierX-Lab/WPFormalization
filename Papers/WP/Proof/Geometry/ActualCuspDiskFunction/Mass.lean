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
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.FilledCuspMeasure
open WP.V5.Task2.CriticalMoving Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Exact local norm, using the PREVIOUS actual cusp measure and the same
original function. The missing point has no stipulated regularity. -/
theorem diskFunction_metric_mass (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ) (hf:Measurable f):
    (∫⁻w in {w:ℂ|w≠0 ∧ ‖w‖<1},ENNReal.ofReal (diskFactor (2*Real.sinh e) w)*
      ENNReal.ofReal (‖diskFunction C j e he hes f w‖^2))=
      ∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂cuspMeasure C j e:=by
  rw [←original_cusp_parameter_metric_lintegral]
  have htest:Measurable (fun x=>ENNReal.ofReal (‖f x‖^2)):=by fun_prop
  rw [cuspMeasure,lintegral_map htest (projectedPhysical_measurable C j (uniformHeight e))]
  apply lintegral_congr_ae
  have hsm:=parameterStrip_measurable e (uniformHeight e)
  change ∀ᵐp∂(volume.withDensity
      (fun p:ℝ×ℝ=>ENNReal.ofReal ((CuspDisk.density (2*Real.sinh e) p.2)^2))).restrict
        (parameterStrip e (uniformHeight e)),_
  filter_upwards [self_mem_ae_restrict hsm] with p hp
  have hup:0≤p.2:=by have hh:=hp.2;linarith
  have hfun:=diskFunction_physical C j e he hes f p.1 ⟨p.2,hup⟩
  dsimp only at hfun ⊢
  rw [hfun]

/-- Euclidean L2 at the actual filled puncture is DERIVED from the old
quotient L2 norm, explicit metric domination and the proven positive
lower bound of the fixed smooth disk factor. No new norm field is used. -/
theorem actual_disk_function_memLp (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ) (hf:Measurable f)
    (hL2:MemLp f 2 (OrbitSurface.area C.lift.group)):
    MemLp (diskFunction C j e he hes f) 2
      (volume.restrict {w:ℂ|w≠0 ∧ ‖w‖<1}):=by
  let F:=diskFunction C j e he hes f
  let D:Set ℂ:={w|w≠0 ∧ ‖w‖<1}
  have hF:Measurable F:=diskFunction_measurable C j e he hes f hf
  have hold:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group)<⊤:=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _=>sq_nonneg _))).mp
      ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).hasFiniteIntegral
  have hweighted:(∫⁻w in D,ENNReal.ofReal (diskFactor (2*Real.sinh e) w)*
      ENNReal.ofReal (‖F w‖^2))<⊤:=by
    rw [diskFunction_metric_mass C j e he hes f hf]
    exact lt_of_le_of_lt (lintegral_mono' 
      ((cuspMeasure_le_original C j e he hes.le).trans Measure.restrict_le_self) le_rfl) hold
  have hb:0<2*Real.sinh e:=by positivity [Real.sinh_pos_iff.mpr he]
  obtain ⟨m,_M,hm,_hM,hbounds⟩:=fixed_disk_uniform_bounds hb
  have hdom:(∫⁻w in D,ENNReal.ofReal (‖F w‖^2))≤
      ENNReal.ofReal (1/m)*(∫⁻w in D,ENNReal.ofReal (diskFactor (2*Real.sinh e) w)*
        ENNReal.ofReal (‖F w‖^2)):=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' ((isOpen_ne: IsOpen {w:ℂ|w≠0}).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
    intro w hw
    have hfactor:= (hbounds w hw.2.le).1
    have hscale:1≤(1/m)*diskFactor (2*Real.sinh e) w:=by
      rw [one_div,mul_comm,←div_eq_mul_inv]
      exact (one_le_div hm).mpr hfactor
    calc
      ENNReal.ofReal (‖F w‖^2)≤
          ENNReal.ofReal (((1/m)*diskFactor (2*Real.sinh e) w)*‖F w‖^2):=
        ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _) hscale)
      _=ENNReal.ofReal (1/m)*(ENNReal.ofReal (diskFactor (2*Real.sinh e) w)*
          ENNReal.ofReal (‖F w‖^2)):=by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),mul_assoc]
  have hfinite:(∫⁻w in D,ENNReal.ofReal (‖F w‖^2))<⊤:=
    lt_of_le_of_lt hdom (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hweighted)
  apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
  exact ⟨(hF.norm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _=>sq_nonneg _))).mpr hfinite⟩

end WP.V5.Spectral.CuspDiskFunction
