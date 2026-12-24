import Papers.WP.Proof.Combinatorics.CarrierBox.Allocation
import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.FixedProfile

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ClassifiedWeight
open WP.External WP.V5.Stage1.GraphLabels WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.ActualBoundaryGraph
open scoped BigOperators

/-- The source classification is applied to the literal finite actual WP
volume sum. This is not an orbital expectation or an integration field. -/
def classifiedLabeledWeight (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (h0 k sigma u0 v0 w c : ℕ) (p : Fin w → ℕ)
    (h ac kc : Fin c → ℕ) (g n : ℕ)
    (Lc : ∀ i, Fin (capDegrees u0 v0 i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ)
    (R : ∀ i, Fin (kc i) → ℝ) : ℝ :=
  labeledGraphGenusSum P G g n
    (joinedAllocations (u0+v0) w (g-fixedGraphGenusDeficit h0 k sigma (u0+v0+w) c) p)
    (joinedDegrees (capDegrees u0 v0) p) (joinedLengths (capDegrees u0 v0) p Lc Ls) h ac kc R

end WP.V5.Stage1.ClassifiedWeight
