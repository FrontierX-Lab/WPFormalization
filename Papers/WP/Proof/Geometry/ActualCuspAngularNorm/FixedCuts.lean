import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.SumNorm

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspAngularNorm
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Spectral.UniformCusps
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- ONE fixed inner cutoff, chosen from the genuine outer Margulis cutoff;
its genus/cusp independence is mathematical data, not an estimate premise. -/
def normInnerCut:ℝ:=Real.arsinh (Real.sinh (1/8:ℝ)/2)

lemma normInnerCut_pos:0<normInnerCut:=by
  unfold normInnerCut
  exact Real.arsinh_pos_iff.mpr (by positivity [Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1/8)])

lemma normInnerCut_le_outer:normInnerCut≤(1/8:ℝ):=by
  apply Real.sinh_le_sinh.mp
  rw [normInnerCut,Real.sinh_arsinh]
  have hh:0≤Real.sinh (1/8:ℝ):=Real.sinh_nonneg_iff.mpr (by norm_num)
  linarith

lemma normInnerCut_height:uniformHeight (1/8:ℝ)=uniformHeight normInnerCut/2:=by
  have hs:Real.sinh (1/8:ℝ)≠0:=(Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1/8)).ne'
  unfold uniformHeight normInnerCut
  rw [Real.sinh_arsinh]
  field_simp

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Actual genus/cusp-uniform norm comparison with internally supplied
physical cuts. The original full L2 norm is controlled by the literal compact
core mass and the SAME original closed-graph energy, including zero cusps. -/
theorem actual_uniform_cusp_norm_control
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (f:ActualPDE.Surface C.lift.group→ℂ)
    (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f):
    (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group) ≤
      9*(∫⁻x in uniformCore C normInnerCut normInnerCut_pos,
        ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group)+
      8*WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f):=by
  exact actual_closed_graph_cusp_norm_control C hG normInnerCut (1/8)
    (uniformHeight normInnerCut) normInnerCut_pos
    (normInnerCut_le_outer.trans (by norm_num)) (by norm_num) (by norm_num)
    (uniform_height_pos normInnerCut normInnerCut_pos) rfl normInnerCut_height f hf

end WP.V5.Spectral.CuspAngularNorm
