import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeMaurerDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeTwoRead

/-! The partition-weighted Maurer form and its exterior derivative on two tangent vectors. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open ExteriorAlgebra

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V}
variable (g : Gauge z)

theorem value_m (u : V) :
    (m g).map (valueOne u) = logarithmic g.frame z u := by
  ext i j
  simp only [Matrix.map_apply,m,logarithmic,Matrix.mul_apply,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change valueOne u (ι ℂ (fderiv ℂ (fun t => (g.frame t).val i k) z) *
    algebraMap ℂ (Forms V) ((g.frame z).inv k j)) = _
  rw [← Algebra.commutes,← Algebra.smul_def,map_smul,valueOne_apply,G_apply,
    smul_eq_mul,mul_comm]

def weightedGauge (w : V → ℝ) (t u : V) : Coeff4 :=
  (w t : ℂ) • logarithmic g.frame t u

variable (w : V → ℝ) (hw : DifferentiableAt ℝ w z)

include hw in
theorem weightedGauge_differentiable (v : V) (i j : Fin 4) :
    DifferentiableAt ℝ (fun t => weightedGauge g w t v i j) z :=
  (Complex.ofRealCLM.differentiableAt.comp z hw).mul
    (logarithmic_differentiableAt g v i j)

include hw in
theorem weightedGauge_direction (u v : V) (i j : Fin 4) :
    fderiv ℝ (fun t => weightedGauge g w t v i j) z u =
      (w z : ℂ) * fderiv ℝ (fun t => logarithmic g.frame t v i j) z u +
      logarithmic g.frame z v i j * fderiv ℝ w z u := by
  have he := ((Complex.ofRealCLM.hasFDerivAt.comp z hw.hasFDerivAt).mul
    (logarithmic_differentiableAt g v i j).hasFDerivAt).fderiv
  exact congrArg (fun p : V →L[ℝ] ℂ => p u) he

include hw in
theorem weightedGauge_curl (u v : V) (i j : Fin 4) :
    fderiv ℝ (fun t => weightedGauge g w t v i j) z u -
      fderiv ℝ (fun t => weightedGauge g w t u i j) z v =
      readExterior ![u,v] (slot (fderiv ℝ w z) (m g) i j) +
      (w z : ℂ) * valueTwo u v ((m g ^ 2) i j) := by
  rw [weightedGauge_direction g w hw,weightedGauge_direction g w hw,
    read_slot _ _ (m_degree g),valueTwo_square _ (m_degree g),value_m,value_m,
    ← maurer_derivative]
  have hv (r : V) : valueOne r (m g i j) = logarithmic g.frame z r i j :=
    congrArg (fun A => A i j) (value_m g r)
  rw [hv,hv]
  ring

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
