import Papers.WP.Proof.Local.TwoCarrierUncappedHistogram.Kernels
import Papers.WP.Proof.Local.TwoCarrierTypedWhole.Expressions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairUncappedHist
open WP.V5.Stage1.PairTypedEdges
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.Stage1.PairFixedTypes
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairHistogram
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)

/-- The exact printed histogram and root/exterior cusp multinomial. -/
def wholePrintedExteriorIntegral (g n k1 k2:ℕ)(tg ta:Fin 2→ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:SlotPattern (k1+k2),∑'h:Fin (Fintype.card (Vertex p)+1)→ℕ,
    ∑a∈Finset.finsuppAntidiag (Finset.univ:Finset (Fin (Fintype.card (Vertex p)+1))) n,
      ((n.factorial:ℝ≥0∞)/
        (((a (selectedRoots p 0)).factorial:ℝ≥0∞)*((a (selectedRoots p 1)).factorial:ℝ≥0∞)*
          ∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),((a v).factorial:ℝ≥0∞)))*
      ∫⁻y:PositiveLengths (Fintype.card p.Edge),
        (if ExteriorTypes p h a tg ta then
          uncappedHistogramKernel F g p (Equiv.refl _) h a y R S hR hS j k hj hk f q else 0)*
        ∏i,ENNReal.ofReal (y.val i)
          ∂positiveLengthMeasure

def wholePrintedEmptyIntegral (g n k1 k2:ℕ)(tg ta:Fin 2→ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,
    ∑a∈Finset.finsuppAntidiag (Finset.univ:Finset (Fin 2)) n,
      ((n.factorial:ℝ≥0∞)/(((a 0).factorial:ℝ≥0∞)*((a 1).factorial:ℝ≥0∞)))*
      ∫⁻y:PositiveLengths (Fintype.card (EmptyPair p.val)),
        (if EmptyTypes h0 h1 a tg ta then
          uncappedEmptyHistogramKernel F p.val p.property h0 h1 a (Equiv.refl _) g y
            R S hR hS j k hj hk f q else 0)*∏i,ENNReal.ofReal (y.val i)
          ∂positiveLengthMeasure

def wholePrintedAllocationIntegral (g n k1 k2:ℕ)(tg ta:Fin 2→ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
    (wholePrintedExteriorIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q+
     wholePrintedEmptyIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q)

end WP.V5.Stage1.PairUncappedHist
