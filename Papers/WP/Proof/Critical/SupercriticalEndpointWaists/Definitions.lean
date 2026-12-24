import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters

/-! Long single planar waists in (Q.4), with the cutoffs of (Q.2). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointWaists
open WP.RandomGeometry WP.V5.DenseGeometry

/-- The physical length bound for the ratio test on a planar side of area
`2π(k-1)`. -/
def qLongWaistRadius (u : ℝ) (k : ℕ) : ℝ :=
  2 * Real.pi * u * ((k : ℝ) - 1)

/-- All stable cusp allocations above the real cutoff. -/
def qLongWaistTypes (n : ℕ) (K : ℝ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun k => K < (k : ℝ))

/-- The weight in the (Q.4) first-moment sum. -/
def qLongWaistWeight (P : PsiTheory) (x u : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) - 1) ^ 2 * generalPlanarTypeWeight P k x *
    Real.exp (qLongWaistRadius u k)

/-- The cutoff `K = C₁ L / ε` chosen before sampling. -/
def qWaistCutoff (g n : ℕ) (C₁ : ℝ) : ℝ :=
  C₁ * Real.log ((n : ℝ) + 2) / denseEpsilon g n

/-- The ratio threshold `u = c δ / K` from the proof of (Q.4). -/
def qWaistRatio (g n : ℕ) (C₁ c : ℝ) : ℝ :=
  c * (Real.log ((n : ℝ) + 2))⁻¹ / qWaistCutoff g n C₁

end WP.V5.EndpointWaists
