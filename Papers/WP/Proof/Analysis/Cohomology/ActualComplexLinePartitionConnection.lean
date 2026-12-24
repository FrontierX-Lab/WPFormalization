import Papers.WP.Proof.Analysis.Cohomology.ActualComplexLineGaugeCocycle

/-! A finite partition of unity turns actual line-frame transitions into
connection forms with the correct transformation law on chart overlaps. -/

noncomputable section
set_option autoImplicit false

open Filter ContinuousAlternatingMap
open scoped BigOperators Topology

namespace WP.Geometry.Cohomology

variable {E F J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]

/-- The partition-weighted logarithmic corrections in one frame. -/
def complexLinePartitionConnection (weight : J → E → ℝ) (frame : J → E → ℂ) :
    E → E [⋀^Fin 1]→L[ℝ] ℂ :=
  fun x => ∑ j, weight j x • complexLineGaugeForm (frame j) x

/-- On a chart overlap the weighted local connection satisfies the actual
line-frame law. Only terms with nonzero weight need a live cocycle identity. -/
theorem complexLinePartitionConnection_overlap
    (f : F → E) (g : F → ℂ) (ρ : J → F → ℝ) (σ : J → E → ℝ)
    (left : J → F → ℂ) (right : J → E → ℂ) {x : F}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg₀ : g x ≠ 0)
    (hWeight : ∀ j, ρ j x = σ j (f x)) (hOne : ∑ j, ρ j x = 1)
    (hFrame : ∀ j, ρ j x ≠ 0 →
      DifferentiableAt ℝ (right j) (f x) ∧ right j (f x) ≠ 0 ∧
        left j =ᶠ[𝓝 x] fun y => g y * right j (f y)) :
    complexLinePartitionConnection ρ left x =
      (complexLinePartitionConnection σ right (f x)).compContinuousLinearMap (fderiv ℝ f x) +
        complexLineGaugeForm g x := by
  let pull : (E [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] (F [⋀^Fin 1]→L[ℝ] ℂ) :=
    compContinuousLinearMapCLM (fderiv ℝ f x)
  change (∑ j, ρ j x • complexLineGaugeForm (left j) x) =
    pull (∑ j, σ j (f x) • complexLineGaugeForm (right j) (f x)) + complexLineGaugeForm g x
  calc
    _ = ∑ j, ρ j x • (pull (complexLineGaugeForm (right j) (f x)) + complexLineGaugeForm g x) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : ρ j x = 0
      · simp [h]
      · obtain ⟨hDeriv, hNonzero, hEq⟩ := hFrame j h
        have hSame : complexLineGaugeForm (left j) x =
            complexLineGaugeForm (fun y => g y * right j (f y)) x := by
          unfold complexLineGaugeForm
          rw [hEq.self_of_nhds, hEq.fderiv_eq]
        rw [hSame, complexLineGaugeForm_mul_pullback f g (right j) hf hg hDeriv hg₀ hNonzero]
        exact congrArg (ρ j x • ·) (add_comm _ _)
    _ = _ := by
      simp only [smul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_smul, hOne, one_smul, _root_.map_sum]
      apply congrArg (fun v => v + complexLineGaugeForm g x)
      apply Finset.sum_congr rfl
      intro j _
      rw [hWeight j, _root_.map_smul]

end WP.Geometry.Cohomology
