import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic

/-! Differential of the two original four-puncture trace coordinates in
the log-lambda ratios of their unique cubic triangle. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- The two shifted traces as functions of the literal log side ratios. -/
def bcTwoLeafTracePair (p : ℝ × ℝ) : ℝ × ℝ :=
  let x := Real.exp p.1
  let y := Real.exp p.2
  let s := x + y + 1
  (s^2 / (x*y),s^2 / y)

private def bcTwoLeafLogSum (p : ℝ × ℝ) : ℝ :=
  Real.log (Real.exp p.1 + Real.exp p.2 + 1)

private def bcTwoLeafLogSumDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (Real.exp p.1 + Real.exp p.2 + 1)⁻¹ •
    (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem bc_two_leaf_log_sum_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt bcTwoLeafLogSum (bcTwoLeafLogSumDerivative p) p := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h₀ := (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p F.hasFDerivAt
  have h₁ := (Real.hasDerivAt_exp p.2).comp_hasFDerivAt p S.hasFDerivAt
  have h := (h₀.add h₁).add_const 1
  exact (Real.hasDerivAt_log (x := Real.exp p.1 + Real.exp p.2 + 1)
    (by positivity)).comp_hasFDerivAt p h

private theorem bc_two_leaf_trace_pair_as_exp (p : ℝ × ℝ) :
    bcTwoLeafTracePair p =
      (Real.exp (2 * bcTwoLeafLogSum p - p.1 - p.2),
        Real.exp (2 * bcTwoLeafLogSum p - p.2)) := by
  have hp : 0 < Real.exp p.1 + Real.exp p.2 + 1 := by positivity
  unfold bcTwoLeafTracePair bcTwoLeafLogSum
  simp only [Real.exp_sub,show ∀ a : ℝ, 2*a = a+a by intro a; ring,
    Real.exp_add (Real.log _),Real.exp_log hp]
  apply Prod.ext <;> ring

/-- Explicit differential of the pair of true shifted traces. -/
def bcTwoLeafTracePairDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  let Q := bcTwoLeafLogSumDerivative p
  ((bcTwoLeafTracePair p).1 • ((2 : ℝ) • Q - F - S)).prod
    ((bcTwoLeafTracePair p).2 • ((2 : ℝ) • Q - S))

theorem bc_two_leaf_trace_pair_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt bcTwoLeafTracePair (bcTwoLeafTracePairDerivative p) p := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL := bc_two_leaf_log_sum_hasFDerivAt p
  have h₀ := ((hL.const_smul (2 : ℝ)).sub F.hasFDerivAt).sub S.hasFDerivAt
  have h₁ := (hL.const_smul (2 : ℝ)).sub S.hasFDerivAt
  have hE₀ := (Real.hasDerivAt_exp (2 * bcTwoLeafLogSum p - p.1 - p.2)).comp_hasFDerivAt p h₀
  have hE₁ := (Real.hasDerivAt_exp (2 * bcTwoLeafLogSum p - p.2)).comp_hasFDerivAt p h₁
  convert hE₀.prodMk hE₁ using 1
  · funext z
    exact bc_two_leaf_trace_pair_as_exp z
  · rw [bcTwoLeafTracePairDerivative,bc_two_leaf_trace_pair_as_exp p]

/-- The signed determinant of the shifted trace pair in the two
physical logarithmic side coordinates. -/
theorem bc_two_leaf_trace_pair_derivative_det (p : ℝ × ℝ) :
    let x := Real.exp p.1
    let y := Real.exp p.2
    let z := bcTwoLeafTracePair p
    LinearMap.det (bcTwoLeafTracePairDerivative p).toLinearMap =
      z.1 * z.2 * (1 + x - y) / (x + y + 1) := by
  intro x y z
  have hS : 0 < x + y + 1 := by dsimp only [x,y]; positivity
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,Module.Basis.finTwoProd_zero,Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr,Matrix.cons_val_zero,Matrix.cons_val_one,
    ContinuousLinearMap.coe_coe]
  change _ = (bcTwoLeafTracePair p).1 * (bcTwoLeafTracePair p).2 *
    (1 + Real.exp p.1 - Real.exp p.2) / (Real.exp p.1 + Real.exp p.2 + 1)
  dsimp only [bcTwoLeafTracePairDerivative,bcTwoLeafLogSumDerivative]
  simp only [ContinuousLinearMap.prod_apply,sub_apply,smul_apply,add_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_eq_mul,mul_one,
    mul_zero,sub_zero,zero_add,add_zero]
  set s := Real.exp p.1 + Real.exp p.2 + 1
  have hs : s ≠ 0 := hS.ne'
  field_simp [hs]
  dsimp only [s]
  ring

end WP.V5.Brownian.BC.FiniteForestGeometry
