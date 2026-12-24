import Papers.WP.Proof.Statements.QuantitativeAdjacent
import Papers.WP.Proof.Statements.LogarithmicComparison
import Papers.WP.Proof.Statements.TopAnchor
import Papers.WP.Proof.Statements.BracketDifferences
import Papers.WP.Proof.Statements.BottomLogBound
import Papers.WP.Proof.Statements.AdjacentEndpointLimits
import Papers.WP.Proof.Coefficients.DegreeProfileRegularity
import Papers.WP.Proof.Coefficients.InstantonNormalization
import Papers.WP.Proof.Coefficients.AdjacentBulkSecants
import Papers.WP.Proof.Coefficients.BracketAdjacentStructure
import Papers.WP.Proof.Geometry.NefMixedIntersection

/-! Unchanged literal numerical coefficient definitions. -/
set_option autoImplicit false
noncomputable section
universe u v
namespace WP.Task2.CoefficientsWindows
open Set Filter Asymptotics WP.Coefficients WP.External
open scoped Topology

def linearMeshProfile (P : PsiTheory) (g : ℕ) (α : ℝ) : ℝ :=
  let k : ℕ := ⌊(g : ℝ)*α⌋₊
  let w : ℝ := (g : ℝ)*α-k
  (1-w)*logComparisonG P g k/g + w*logComparisonG P g (k+1)/g

def coefficientParentScale (g : ℕ) : ℝ :=
  Real.Gamma (2*(g : ℝ)-1) * (4*Real.pi^2)^(2*g-2) / Real.sqrt g

end WP.Task2.CoefficientsWindows
