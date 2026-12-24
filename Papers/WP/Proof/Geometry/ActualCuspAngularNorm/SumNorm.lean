import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.LocalMass

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspAngularNorm
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

lemma source_cusp_sum_lintegral (e:ℝ) (he:0<e) (heq:e≤1/4)
    (F:OrbitSurface C.lift.group→ℝ≥0∞):
    (∑j:Fin C.atlas.count,∫⁻x in cuspRegion C.lift.group e (C.atlas.generator j),F x
      ∂OrbitSurface.area C.lift.group)=
    ∫⁻x in (uniformCore C e he)ᶜ,F x ∂OrbitSurface.area C.lift.group:=by
  unfold uniformCore
  rw [compl_compl,lintegral_iUnion
    (fun j=>(uniform_tail_range_open C j e he).measurableSet)
    (fun i j hij=>uniform_tails_disjoint C e he heq i j hij),tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  rw [uniform_tail_range]

lemma source_cusp_sum_lintegral_le (e:ℝ) (he:0<e) (heq:e≤1/4)
    (F:OrbitSurface C.lift.group→ℝ≥0∞):
    (∑j:Fin C.atlas.count,∫⁻x in cuspRegion C.lift.group e (C.atlas.generator j),F x
      ∂OrbitSurface.area C.lift.group) ≤ ∫⁻x,F x ∂OrbitSurface.area C.lift.group:=by
  rw [source_cusp_sum_lintegral C e he heq F]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

/-- Uniform actual cusp norm comparison, with constants 9 and 8 independent
of genus and the COMPLETE original cusp count. No test vanishes at infinity,
no radial support or pre-existing regularization/norm estimate is assumed. -/
theorem actual_cusp_norm_control (ei eo Y:ℝ)
    (hi:0<ei) (hiq:ei≤1/4) (ho:0<eo) (hoq:eo≤1/4) (hY:0<Y)
    (hinner:uniformHeight ei=Y) (houter:uniformHeight eo=Y/2)
    (f:ActualPDE.Surface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet):
    (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group) ≤
    9*(∫⁻x in uniformCore C ei hi,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group)+
    8*(∫⁻x,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
      ∂OrbitSurface.area C.lift.group):=by
  let K:=uniformCore C ei hi
  let F:OrbitSurface C.lift.group→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖f x‖^2)
  let D:OrbitSurface C.lift.group→ℝ≥0∞:=fun x=>ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
  let μ:=OrbitSurface.area C.lift.group
  have hK:MeasurableSet K:=(uniform_core_closed C ei hi).measurableSet
  have hT:(∫⁻x in Kᶜ,F x ∂μ) ≤ 8*(∫⁻x in K,F x ∂μ)+8*(∫⁻x,D x ∂μ):=by
    rw [←source_cusp_sum_lintegral C ei hi hiq F]
    calc
      _ ≤ ∑j:Fin C.atlas.count,
          (8*(∫⁻x in cuspRegion C.lift.group eo (C.atlas.generator j),K.indicator F x ∂μ)+
          8*(∫⁻x in cuspRegion C.lift.group eo (C.atlas.generator j),D x ∂μ)):=
        Finset.sum_le_sum (fun j _=>actual_local_cusp_mass_control C j ei eo Y hi hiq ho hoq hY hinner houter f hf)
      _ = 8*(∑j:Fin C.atlas.count,∫⁻x in cuspRegion C.lift.group eo (C.atlas.generator j),K.indicator F x ∂μ)+
          8*(∑j:Fin C.atlas.count,∫⁻x in cuspRegion C.lift.group eo (C.atlas.generator j),D x ∂μ):=by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
      _ ≤ 8*(∫⁻x,K.indicator F x ∂μ)+8*(∫⁻x,D x ∂μ):=by
        exact add_le_add (mul_le_mul_of_nonneg_left (source_cusp_sum_lintegral_le C eo ho hoq (K.indicator F)) (by positivity))
          (mul_le_mul_of_nonneg_left (source_cusp_sum_lintegral_le C eo ho hoq D) (by positivity))
      _ = _ :=by rw [lintegral_indicator hK]
  change (∫⁻x,F x ∂μ) ≤ 9*(∫⁻x in K,F x ∂μ)+8*(∫⁻x,D x ∂μ)
  rw [←lintegral_add_compl F hK]
  calc
    _ ≤ (∫⁻x in K,F x ∂μ)+(8*(∫⁻x in K,F x ∂μ)+8*(∫⁻x,D x ∂μ)) :=
      add_le_add le_rfl hT
    _ = _ :=by ring

/-- The comparison is for the SAME actual closed differential graph and
original square-integrable representative, via the already approved ordinary
form dictionary only. No Neumann/minmax/filled-spectrum input is consumed. -/
theorem actual_closed_graph_cusp_norm_control
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (ei eo Y:ℝ) (hi:0<ei) (hiq:ei≤1/4) (ho:0<eo) (hoq:eo≤1/4) (hY:0<Y)
    (hinner:uniformHeight ei=Y) (houter:uniformHeight eo=Y/2)
    (f:ActualPDE.Surface C.lift.group→ℂ)
    (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f):
    (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group) ≤
      9*(∫⁻x in uniformCore C ei hi,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group)+
      8*WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f):=by
  rw [actual_smooth_closed_energy_eq_surface_integral C.lift.group hG f hf]
  exact actual_cusp_norm_control C ei eo Y hi hiq ho hoq hY hinner houter f (hf.1.of_le (by simp))

end WP.V5.Spectral.CuspAngularNorm
