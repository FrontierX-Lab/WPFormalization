import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Multinomial
import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Ranks

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedEdges
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.Stage1.PairFixedTypes
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairHistogram
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)

/-- Literal ordered physical edge arrays with the fixed two root types. -/
def orderedExteriorIntegral (g n r M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:SlotPattern (k1+k2),∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
    ∑e:Fin r≃Fin (Fintype.card p.Edge),∫⁻x:PositiveLengths r,
      (if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
        admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)*
      ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W)

def orderedEmptyIntegral (g n r M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
    ∑e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),∫⁻x:PositiveLengths r,
      (if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
        emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q else 0)*
      ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W)

/-- One canonical edge array, retaining the original length box. -/
def canonicalExteriorIntegral (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:SlotPattern (k1+k2),∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
    ∫⁻y:PositiveLengths (Fintype.card p.Edge),
      (if ExteriorTypes p a.1 (cutCuspHistogram a.2) tg ta then
        admissiblePositiveKernel F g M p a (Equiv.refl _) y R S hR hS j k hj hk f q else 0)*
      ∏i,ENNReal.ofReal (y.val i)
        ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)

def canonicalEmptyIntegral (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
    ∫⁻y:PositiveLengths (Fintype.card (EmptyPair p.val)),
      (if EmptyTypes h0 h1 (cutCuspHistogram cs) tg ta then
        emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs (Equiv.refl _) g M y
          R S hR hS j k hj hk f q else 0)*∏i,ENNReal.ofReal (y.val i)
        ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (EmptyPair p.val)) W)

/-- The exact printed histogram and root/exterior cusp multinomial. -/
def printedExteriorIntegral (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:SlotPattern (k1+k2),∑'h:Fin (Fintype.card (Vertex p)+1)→ℕ,
    ∑a∈Finset.finsuppAntidiag (Finset.univ:Finset (Fin (Fintype.card (Vertex p)+1))) n,
      ((n.factorial:ℝ≥0∞)/
        (((a (selectedRoots p 0)).factorial:ℝ≥0∞)*((a (selectedRoots p 1)).factorial:ℝ≥0∞)*
          ∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),((a v).factorial:ℝ≥0∞)))*
      ∫⁻y:PositiveLengths (Fintype.card p.Edge),
        (if ExteriorTypes p h a tg ta then
          histogramAdmissiblePositiveKernel F g M p (Equiv.refl _) h a y R S hR hS j k hj hk f q else 0)*
        ∏i,ENNReal.ofReal (y.val i)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)

def printedEmptyIntegral (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,
    ∑a∈Finset.finsuppAntidiag (Finset.univ:Finset (Fin 2)) n,
      ((n.factorial:ℝ≥0∞)/(((a 0).factorial:ℝ≥0∞)*((a 1).factorial:ℝ≥0∞)))*
      ∫⁻y:PositiveLengths (Fintype.card (EmptyPair p.val)),
        (if EmptyTypes h0 h1 a tg ta then
          emptyHistogramAdmissibleKernel F p.val p.property h0 h1 a (Equiv.refl _) g M y
            R S hR hS j k hj hk f q else 0)*∏i,ENNReal.ofReal (y.val i)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (EmptyPair p.val)) W)

def orderedAllocationIntegral (g n r M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
    (orderedExteriorIntegral F g n r M k1 k2 tg ta W R S hR hS j k hj hk f q+
     orderedEmptyIntegral F g n r M k1 k2 tg ta W R S hR hS j k hj hk f q)

def canonicalAllocationIntegral (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
    (canonicalExteriorIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q+
     canonicalEmptyIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q)

def printedAllocationIntegral (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
    (printedExteriorIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q+
     printedEmptyIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q)

end WP.V5.Stage1.PairTypedEdges
