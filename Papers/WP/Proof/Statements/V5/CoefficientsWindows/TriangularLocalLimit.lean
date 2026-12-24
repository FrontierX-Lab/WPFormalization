import Papers.WP.Proof.Coefficients.V5TriangularUniform.UniformThreshold
import Papers.WP.Proof.Coefficients.V5TriangularPMFBounds.TwoAtom
import Papers.WP.Proof.Statements.UniformSaddle
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Faithful Task2 statements for the general triangular-array lemma F.2.
The distribution is an actual PMF, and iid sums are constructed by convolution.
The logarithm is a three-times differentiable lift of the characteristic function on the interval,
not the discontinuous principal logarithm. No conclusion is an interface field.
Theorem admissions are temporary Task2 statements, not stage-one proofs. -/
noncomputable section
namespace WP.Task2.CoefficientsWindows
open Set Filter
open scoped Topology

/-- The variance estimate used in F.2. -/
-- Blueprint association proposed for "v5:rev:lem:triangular-local-limit"; root owns the actual binding.
theorem variance_two_atom_lower (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j * (j : ℝ)^2)) :
    atomMass p 0 * atomMass p 1 ≤ lawVariance p := by
  exact WP.V5.CoefficientsVolume.TriangularPMF.variance_two_atom_lower_proof p hsecond

/-- The exact two-atom Fourier contraction F.6, for all real angles. -/
-- Blueprint association proposed for "v5:rev:eq:tll-fourier"; root owns the actual binding.
theorem two_atom_fourier_contraction (p : PMF ℕ) (θ : ℝ) :
    ‖lawCharacteristic p θ‖^2 ≤
      1 - 2 * atomMass p 0 * atomMass p 1 * (1-Real.cos θ) := by
  exact WP.V5.CoefficientsVolume.TriangularPMF.two_atom_fourier_contraction_proof p θ

/-- F.2/F.5: one threshold works for every law and scale with the same c,C.
This is the uniform relative central-mass statement, including |m-h*mean|≤1.
The iid probability is not an arbitrary coefficient or a supplied function. -/
-- Blueprint association proposed for "v5:rev:lem:triangular-local-limit", blueprint "v5:rev:eq:tll-conclusion"; root owns the actual binding.
theorem triangular_local_limit_uniform (c C : ℝ) (hc : 0<c) (hC : 0<C) :
    ∀ ε : ℝ, 0<ε → ∃ M : ℝ, 0<M ∧
      ∀ h : ℕ, 1≤h → ∀ p : PMF ℕ, ∀ z : ℝ,
        TriangularHypotheses p z c C → M ≤ (h : ℝ)*z →
        ∀ m : ℕ, |(m : ℝ)-(h : ℝ)*lawMean p| ≤ 1 →
          |Real.sqrt (2*Real.pi*(h : ℝ)*lawVariance p)*iidSumMass p h m-1| ≤ ε := by
  exact WP.V5.CoefficientsVolume.TriangularUniform.triangular_local_limit_uniform_proof c C hc hC

end WP.Task2.CoefficientsWindows
