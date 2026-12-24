import Papers.WP.Proof.Analysis.Cohomology.ActualRealExteriorCutoffProduct

/-! When local weights form a partition of unity, their exterior derivative
contributions add to zero against the same real form. -/

noncomputable section
set_option autoImplicit false

open Filter ContinuousAlternatingMap
open scoped BigOperators Topology

namespace WP.Geometry.Cohomology

variable {E F J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] {n : ℕ}

private def cutoffInsertion (α : E [⋀^Fin n]→L[ℝ] ℝ) :
    (E →L[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin (n + 1)]→L[ℝ] ℝ) := by
  let scale : (E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℝ) :=
    { toFun := fun φ => φ.smulRight α
      map_add' := fun φ ψ => by
        apply ContinuousLinearMap.ext
        intro y
        change (φ y + ψ y) • α = φ y • α + ψ y • α
        exact add_smul (φ y) (ψ y) α
      map_smul' := fun c φ => by
        apply ContinuousLinearMap.ext
        intro y
        change (c * φ y) • α = c • (φ y • α)
        exact mul_smul c (φ y) α }
  exact (alternatizeUncurryFinCLM ℝ E ℝ).toLinearMap.comp scale

private theorem cutoffInsertion_eq (χ : E → ℝ) (α : E → E [⋀^Fin n]→L[ℝ] ℝ) (x : E) :
    cutoffInsertion (α x) (fderiv ℝ χ x) = realExteriorCutoffDerivative χ α x :=
  rfl

/-- The terms containing the derivatives of a finite smooth partition cancel
in the chart on which the weights are defined. The equality to one is local. -/
theorem realExteriorCutoffDerivative_partition_sum (cutoff : J → E → ℝ)
    (α : E → E [⋀^Fin n]→L[ℝ] ℝ) (x : E)
    (hDiff : ∀ j, DifferentiableAt ℝ (cutoff j) x)
    (hOne : (fun y => ∑ j, cutoff j y) =ᶠ[𝓝 x] (fun _ => (1 : ℝ))) :
    ∑ j, realExteriorCutoffDerivative (cutoff j) α x = 0 := by
  have hFDeriv : ∑ j, fderiv ℝ (cutoff j) x = 0 := by
    rw [← fderiv_fun_sum (u := Finset.univ) (fun j _ => hDiff j)]
    exact (hOne.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply (𝕜 := ℝ) (x := x) 1)
  simp_rw [← cutoffInsertion_eq]
  rw [← _root_.map_sum, hFDeriv, _root_.map_zero]

/-- Pulling back a cutoff derivative between real charts gives the cutoff
derivative of the pulled-back weight and form. -/
theorem realExteriorCutoffDerivative_pullback {f : E → F} {χ : F → ℝ}
    (α : F → F [⋀^Fin n]→L[ℝ] ℝ) {x : E}
    (hf : DifferentiableAt ℝ f x) (hχ : DifferentiableAt ℝ χ (f x)) :
    realExteriorCutoffDerivative (χ ∘ f)
        (fun y => (α (f y)).compContinuousLinearMap (fderiv ℝ f y)) x =
      (realExteriorCutoffDerivative χ α (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [realExteriorCutoffDerivative, fderiv_comp x hχ hf,
    compContinuousLinearMap_apply, alternatizeUncurryFin_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.smul_apply, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hRemove : (fderiv ℝ f x : E → F) ∘ i.removeNth v =
      i.removeNth ((fderiv ℝ f x : E → F) ∘ v) := by
    funext j
    rfl
  rw [hRemove]

end WP.Geometry.Cohomology
