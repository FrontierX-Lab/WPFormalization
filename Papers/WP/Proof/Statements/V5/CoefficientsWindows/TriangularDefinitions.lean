import Papers.WP.Proof.Statements.V5.CoefficientsWindows.PMFPrimitiveDefinitions

noncomputable section
namespace WP.Task2.CoefficientsWindows
open Set Filter
open scoped Topology

/-- Distribution of a sum of h independent copies, constructed recursively. -/
def iidSumLaw (p : PMF ℕ) : ℕ → PMF ℕ :=
  Nat.rec (PMF.pure 0) (fun _ previous => previous.bind (fun s => p.map (fun j => s+j)))

/-- The literal central probability of the constructed iid sum. -/
def iidSumMass (p : PMF ℕ) (h m : ℕ) : ℝ := atomMass (iidSumLaw p h) m

/-- F.4, including the finite-moment domain implicit in mean and variance.
A three-times differentiable logarithm lift encodes the source's third logarithmic derivative without
silently choosing a principal branch across its cut. -/
-- Blueprint association proposed for "v5:rev:eq:tll-hypotheses"; root owns the actual binding.
def TriangularHypotheses (p : PMF ℕ) (z c C : ℝ) : Prop :=
  0 < z ∧ Summable (fun j : ℕ => atomMass p j * (j : ℝ)^2) ∧
  c*z ≤ atomMass p 0 * atomMass p 1 ∧ lawVariance p ≤ C*z ∧
  (∀ θ ∈ Icc (-Real.pi) Real.pi, lawCharacteristic p θ ≠ 0) ∧
  ∃ ℓ : ℝ → ℂ,
    (∀ θ∈Icc (-Real.pi) Real.pi, DifferentiableAt ℝ ℓ θ ∧
      DifferentiableAt ℝ (deriv ℓ) θ ∧ DifferentiableAt ℝ (iteratedDeriv 2 ℓ) θ) ∧
    ℓ 0 = 0 ∧
    (∀ θ ∈ Icc (-Real.pi) Real.pi, Complex.exp (ℓ θ) = lawCharacteristic p θ) ∧
    ∀ θ ∈ Icc (-Real.pi) Real.pi, ‖iteratedDeriv 3 ℓ θ‖ ≤ C*z

end WP.Task2.CoefficientsWindows
