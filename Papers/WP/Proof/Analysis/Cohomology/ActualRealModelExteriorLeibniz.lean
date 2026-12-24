import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.StdBasis

/-! The left `1 ∧ n` shuffle and the scalar Leibniz identity for the actual
model-space exterior derivative, with its Euclidean coordinate expansion. -/

noncomputable section
set_option autoImplicit false

open ContinuousAlternatingMap
open scoped BigOperators

namespace WP.Geometry.Cohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Wedge a real `1`-form with an actual alternating `n`-form. The first
factor occupies each of the `n + 1` positions with its shuffle sign. -/
def realModelOneWedge (ℓ : E →L[ℝ] ℝ) (α : E [⋀^Fin n]→L[ℝ] ℝ) :
    E [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  alternatizeUncurryFin (ℓ.smulRight α)

/-- Each summand puts the `1`-form in slot `i` and preserves the order of all remaining slots. -/
theorem realModelOneWedge_apply (ℓ : E →L[ℝ] ℝ) (α : E [⋀^Fin n]→L[ℝ] ℝ)
    (v : Fin (n + 1) → E) :
    realModelOneWedge ℓ α v = ∑ i, (-1) ^ i.val • ((ℓ (v i)) • α (i.removeNth v)) := by
  simp only [realModelOneWedge, alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply]

/-- The genuine exterior derivative satisfies the Leibniz rule for multiplying any degree
of differential form by an actual differentiable scalar function. -/
theorem realModel_extDeriv_fun_smul (f : E → ℝ) (α : E → E [⋀^Fin n]→L[ℝ] ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) (hα : DifferentiableAt ℝ α x) :
    extDeriv (fun y => f y • α y) x =
      realModelOneWedge (fderiv ℝ f x) (α x) + f x • extDeriv α x := by
  rw [extDeriv, fderiv_fun_smul hf hα, alternatizeUncurryFin_add, alternatizeUncurryFin_smul]
  exact add_comm _ _

/-- The same Leibniz identity on the actual open part of a model chart, stated with
the within-derivatives used on chart overlaps. -/
theorem realModel_extDerivWithin_fun_smul (f : E → ℝ) (α : E → E [⋀^Fin n]→L[ℝ] ℝ)
    (U : Set E) (x : E) (hU : UniqueDiffWithinAt ℝ U x)
    (hf : DifferentiableWithinAt ℝ f U x) (hα : DifferentiableWithinAt ℝ α U x) :
    extDerivWithin (fun y => f y • α y) U x =
      realModelOneWedge (fderivWithin ℝ f U x) (α x) + f x • extDerivWithin α U x := by
  rw [extDerivWithin, fderivWithin_fun_smul hU hf hα, alternatizeUncurryFin_add,
    alternatizeUncurryFin_smul]
  exact add_comm _ _

set_option maxHeartbeats 500000 in
-- Expand the actual Fréchet derivative in the original standard Euclidean basis.
/-- The derivative alternation in any degree is the sum of the `dx_i` wedges
of the original coefficient derivatives in the `i`th basis direction. -/
theorem realModel_alternatize_coordinateExpansion {d : ℕ}
    (D : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    alternatizeUncurryFin D =
      ∑ i : Fin d, realModelOneWedge (ContinuousLinearMap.proj i) (D (Pi.single i 1)) := by
  have hD : D = ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (D (Pi.single i 1)) := by
    apply ContinuousLinearMap.ext
    intro v
    have hCoord : (∑ i : Fin d, (v i) • Pi.single i (1 : ℝ)) = v := by
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin d)).sum_repr v
    calc
      D v = D (∑ i : Fin d, (v i) • Pi.single i (1 : ℝ)) := congrArg D hCoord.symm
      _ = _ := by
        simp only [_root_.map_sum, _root_.map_smul, _root_.sum_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  calc
    alternatizeUncurryFin D = alternatizeUncurryFin
        (∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (D (Pi.single i 1))) := congrArg _ hD
    _ = _ := by
      simp only [realModelOneWedge, ← alternatizeUncurryFinCLM_apply, _root_.map_sum]

end WP.Geometry.Cohomology
