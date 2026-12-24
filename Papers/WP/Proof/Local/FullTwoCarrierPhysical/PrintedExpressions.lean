import Papers.WP.Proof.Local.FullTwoCarrierPhysical.HistogramMeasurable
import Papers.WP.Proof.Local.FullTwoCarrierPhysical.Expressions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.FullPairPhysical
open WP.External WP.Critical WP.V5.Local WP.V5.GenuineChildCut WP.V5.RawFibre WP.V5.SourceSlotRealization
open WP.V5.CutEdgeReindex WP.V5.Stage1.FullJointMatching WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.PairHistogram
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)

/-- The explicit two-source/complement WP integrals with the original
printed root/exterior cusp multinomial and canonical physical edge coordinates. -/
def printedExteriorIntegral (g n M k1 k2:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:SlotPattern (k1+k2),∑'h:Fin (Fintype.card (Vertex p)+1)→ℕ,
    ∑a∈Finset.finsuppAntidiag (Finset.univ:Finset (Fin (Fintype.card (Vertex p)+1))) n,
      ((n.factorial:ℝ≥0∞)/
        (((a (selectedRoots p 0)).factorial:ℝ≥0∞)*((a (selectedRoots p 1)).factorial:ℝ≥0∞)*
          ∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),((a v).factorial:ℝ≥0∞)))*
        ∫⁻y:PositiveLengths (Fintype.card p.Edge),
          histogramAdmissiblePositiveKernel F g M p (Equiv.refl _) h a y R S hR hS j k hj hk f q*
            ∏i,ENNReal.ofReal (y.val i) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)

/-- The genuine b=0 integral in the same printed coordinates and exact
n!/(a0!a1!) normalization, without a fictitious complementary component. -/
def printedEmptyIntegral (g n M k1 k2:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,
    ∑a∈Finset.finsuppAntidiag (Finset.univ:Finset (Fin 2)) n,
      ((n.factorial:ℝ≥0∞)/(((a 0).factorial:ℝ≥0∞)*((a 1).factorial:ℝ≥0∞)))*
        ∫⁻y:PositiveLengths (Fintype.card (EmptyPair p.val)),
          emptyHistogramAdmissibleKernel F p.val p.property h0 h1 a (Equiv.refl _) g M y R S hR hS j k hj hk f q*
            ∏i,ENNReal.ofReal (y.val i)
              ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (EmptyPair p.val)) W)

/-- Complete printed nonnegative two-root formula, with both ordered
slot factorials; no expected value, bound or equality is a data field. -/
def printedAllocationIntegral (g n M:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (printedExteriorIntegral F g n M k1 k2 W R S hR hS j k hj hk f q+
       printedEmptyIntegral F g n M k1 k2 W R S hR hS j k hj hk f q)

end WP.V5.Stage1.FullPairPhysical
