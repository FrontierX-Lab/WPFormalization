import Papers.WP.Proof.Spectral.Huang.Polynomial.OrbitalLinear
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbitalExpansionDefinitions
import Papers.WP.Proof.HigherOrder.InverseLimitCoefficients

noncomputable section
universe u v w
namespace WP.V5.Spectral.CriticalCountProof
open WP.External WP.HigherOrder Filter Finset
attribute [local instance] Classical.propDecidable

/-- A supporting cutoff chosen from the actual test, with a harmless default
outside the admissible test class. The definition assumes no expansion. -/
def actualFunctionCutoff (f : ℝ → ℝ) : ℝ :=
  if h : f ∈ huangTestSpace then testCutoff ⟨f,h⟩ else 0

lemma actualFunctionCutoff_on_space (f : HuangTestSpace) :
    actualFunctionCutoff (f : ℝ → ℝ) = testCutoff f := by
  simp only [actualFunctionCutoff,dite_eq_left f.property]

/-- The literal same-G inverse-genus limits of the actual orbital expectation.
No existence theorem, old unabsorbed theorem or selected kappa enters this
definition. Genus i+3 only omits a finite inadmissible prefix. -/
def actualLimitCoefficients {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) : HuangCoefficients :=
  fun j n f => inverseLimitCoefficient
    (fun i => huangOrbitalExpectation G H (i+3) n f (actualFunctionCutoff f))
    (fun i => ((i+3:ℕ):ℝ)) j


end WP.V5.Spectral.CriticalCountProof
