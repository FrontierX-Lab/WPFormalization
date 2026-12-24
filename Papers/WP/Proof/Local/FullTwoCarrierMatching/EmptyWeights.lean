import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyEquiv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.TwoRootContraction
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (hc:D.ConnectedWithin Finset.univ)

/-- Exact arbitrary nonnegative weights on the COMPLETE no-exterior
inventory. No unweighted card bound substitutes for this equality. -/
theorem empty_weighted_NN
    (w:(Σp:EmptyPatternIndex (k1+k2),EmptyMatching D c d p.val p.property)→ℝ≥0∞):
    (∑'PQ:EmptyPhysicalLabelPair (k1:=k1) (k2:=k2) D c d hcd,
      w ((emptyCompleteMatchingEquiv D c d hcd hc).symm PQ))=∑'M,w M:=
  Equiv.tsum_eq (emptyCompleteMatchingEquiv D c d hcd hc).symm w

/-- The SAME exact b=0 identity for signed real source weights. -/
theorem empty_weighted_real
    (w:(Σp:EmptyPatternIndex (k1+k2),EmptyMatching D c d p.val p.property)→ℝ):
    (∑'PQ:EmptyPhysicalLabelPair (k1:=k1) (k2:=k2) D c d hcd,
      w ((emptyCompleteMatchingEquiv D c d hcd hc).symm PQ))=∑'M,w M:=
  Equiv.tsum_eq (emptyCompleteMatchingEquiv D c d hcd hc).symm w

/-- The original two ordered root actions are normalized separately,
without any factor for root interchange or an omitted empty branch. -/
theorem empty_normalized_weighted_NN
    (w:(Σp:EmptyPatternIndex (k1+k2),EmptyMatching D c d p.val p.property)→ℝ≥0∞):
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (∑'PQ:EmptyPhysicalLabelPair (k1:=k1) (k2:=k2) D c d hcd,
        w ((emptyCompleteMatchingEquiv D c d hcd hc).symm PQ))=
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*(∑'M,w M):=
  congrArg (fun z:ℝ≥0∞=>((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*z)
    (empty_weighted_NN D c d hcd hc w)

/-- Identical two-factorial normalization for signed real weights. -/
theorem empty_normalized_weighted_real
    (w:(Σp:EmptyPatternIndex (k1+k2),EmptyMatching D c d p.val p.property)→ℝ):
    ((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹*
      (∑'PQ:EmptyPhysicalLabelPair (k1:=k1) (k2:=k2) D c d hcd,
        w ((emptyCompleteMatchingEquiv D c d hcd hc).symm PQ))=
    ((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹*(∑'M,w M):=
  congrArg (fun z:ℝ=>((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹*z)
    (empty_weighted_real D c d hcd hc w)

end WP.V5.Stage1.FullJointMatching
