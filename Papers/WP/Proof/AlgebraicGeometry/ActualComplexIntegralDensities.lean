import Papers.WP.Proof.AlgebraicGeometry.ActualComplexIntegralOperator

/-! Top coefficients of a form with a scalar cutoff or its exterior differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

open MeasureTheory Function ContinuousAlternatingMap

variable {I A : Type} {m n N M : ℕ}

namespace IntegralOperator

variable {C : OpenSmoothChartArrows I A (RealChartPoint m)}

def multiply (β : C.forms m) : IntegralOperator C where
  val i χ x := χ x * β.val i x (Pi.basisFun ℝ (Fin m))
  sum i x _ χ η _ h := by rw [h.self_of_nhds, Finset.sum_mul]
  shift a x hx ψ _ := by
    rw [C.compatible β a hx, realTopForm_comp_basis, Function.comp_apply, mul_left_comm]
  compact i χ hχ hc hs := by
    constructor
    · simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using
        integrable_chartCutoff_coefficient (μ := volume) (C.chartOpen i) hχ hc hs
          (β.property.1 i) (Pi.basisFun ℝ (Fin m))
    · intro x hx
      exact subset_tsupport _ (left_ne_zero_of_mul hx)

variable {B : OpenSmoothChartArrows I A (RealChartPoint (n + 1))}

def derivative (α : B.forms n) : IntegralOperator B where
  val i χ x := realExteriorCutoffDerivative χ (α.val i) x (Pi.basisFun ℝ (Fin (n + 1)))
  sum i x _ χ η hd h := by
    have he := h.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => hd j)] at he
    simp only [realExteriorCutoffDerivative, he, alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply, _root_.sum_apply,
      ContinuousAlternatingMap.smul_apply]
    simp only [Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
  shift a x hx ψ hψ := by
    rw [B.cutoffDerivative_compatible α a (χ := ψ ∘ B.arrow a) hx hψ
      (fun _ _ => rfl), realTopForm_comp_basis]
  compact i χ hχ hc hs := by
    constructor
    · simpa only [one_smul] using integrable_cutoffDerivative_withWeight
        (μ := volume) (η := fun _ => 1) (B.chartOpen i) hχ.contDiffOn contDiffOn_const hc hs
          (α.property.1 i) (Pi.basisFun ℝ (Fin (n + 1)))
    · intro x hx
      by_contra h
      apply hx
      simp only [realExteriorCutoffDerivative, fderiv_of_notMem_tsupport ℝ h,
        ContinuousLinearMap.zero_smulRight, ← alternatizeUncurryFinCLM_apply, _root_.map_zero,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply]

theorem derivative_one (α : B.forms n) (i : I) (x : RealChartPoint (n + 1)) :
    (derivative α).val i (fun _ => 1) x = 0 := by
  simp [derivative, realExteriorCutoffDerivative, ← alternatizeUncurryFinCLM_apply]

end IntegralOperator

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
