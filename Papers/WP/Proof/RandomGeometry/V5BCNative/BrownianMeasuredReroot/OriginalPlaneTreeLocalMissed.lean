import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepConclusion

/-! Events localized to a compact interval of radii and fixed relative
separation from both endpoints. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison

def localizedMissed (A : ℝ) (k j i : ℕ) : Set Observed :=
  {ω | A⁻¹ ≤ ω.1.2 ((0 : I), ω.2) ∧ ω.1.2 ((0 : I), ω.2) ≤ A ∧
    2 ^ (j - k) ≤ i ∧ i + 2 ^ (j - k) < 2 ^ j ∧ ω ∈ missed (2 ^ j) i}

def localExceptions (ω : Observed) (A : ℝ) (k j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 ^ j)).filter (fun i => ω ∈ localizedMissed A k j i)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
