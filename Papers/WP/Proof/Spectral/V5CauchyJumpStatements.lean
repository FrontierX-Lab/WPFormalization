import Mathlib
import Papers.WP.Proof.Analysis.CauchyJump.CauchyJumpLimit
import Papers.WP.Proof.Analysis.CauchyJump.ContinuationVanishing

/-! A precise statement of the independent compact-distribution Cauchy input.
The representation below is the literal cutoff/resolvent pairing with Mathlib
TestFunction and Distribution. No endpoint identification is assumed as a field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving
open Set Filter MeasureTheory
open scoped Topology Distributions

abbrev RealTest := TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤
abbrev ComplexDistribution := Distribution (⊤ : TopologicalSpace.Opens ℝ) ℂ ⊤

/-- A compact cutoff equal to one near the actual distributional support. -/
def IsSupportCutoff (T : ComplexDistribution) (χ : RealTest) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ Distribution.dsupport (fun φ : RealTest => T φ) ⊆ U ∧
    ∀ x ∈ U, χ x = 1

/-- The real/imaginary test kernels give the unique Cauchy pairing off support.
An existential cutoff is sufficient: all cutoffs equal to one near support give
the same distributional pairing. No jump or holomorphic-continuation law is a
component of this definition. -/
def CauchyRepresentation (T : ComplexDistribution) (B : ℂ → ℂ) : Prop :=
  ∀ v : ℂ, v ∉ Complex.ofReal '' Distribution.dsupport (fun φ : RealTest => T φ) →
    ∃ χ R I : RealTest, IsSupportCutoff T χ ∧
      (∀ x : ℝ, R x = χ x * ((v - (x : ℂ))⁻¹).re ∧
        I x = χ x * ((v - (x : ℂ))⁻¹).im) ∧
      B v = T R + Complex.I * T I

/-- The universal classical jump formula, including distributional derivatives
of endpoint atoms. The paper must separately establish the particular transform
representation and continuation to which it applies. -/
theorem compact_distribution_cauchy_jump (T : ComplexDistribution)
    (hcompact : IsCompact (Distribution.dsupport (fun φ : RealTest => T φ))) :
    ∃ B : ℂ → ℂ, CauchyRepresentation T B ∧
      DifferentiableOn ℂ B
        (Complex.ofReal '' Distribution.dsupport (fun φ : RealTest => T φ))ᶜ ∧
      (∀ φ : RealTest,
        Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) *
          (B ((x : ℂ) + Complex.I * (ε : ℂ)) -
            B ((x : ℂ) - Complex.I * (ε : ℂ))))
          (𝓝[>] 0) (𝓝 (-2 * (Real.pi : ℂ) * Complex.I * T φ))) ∧
      (∀ U : Set ℂ, IsOpen U →
        (∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧
          ∀ z ∈ U, z.im ≠ 0 → G z = B z) →
        Distribution.IsVanishingOn (fun φ : RealTest => T φ) {x : ℝ | (x : ℂ) ∈ U}) := by
  let B := CauchyJump.cauchyTransform T hcompact
  have hJump := CauchyJump.cauchyTransform_jump T hcompact
  refine ⟨B, CauchyJump.cauchyTransform_representation T hcompact,
    CauchyJump.cauchyTransform_differentiableOn T hcompact, hJump, ?_⟩
  intro U hU hExtension
  exact CauchyJump.vanishes_of_continuation_and_jump T B hJump U hU hExtension

end WP.V5.Task2.CriticalMoving
