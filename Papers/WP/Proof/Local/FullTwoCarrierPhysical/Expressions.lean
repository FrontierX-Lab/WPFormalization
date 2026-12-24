import Papers.WP.Proof.Local.FullTwoCarrierPhysical.EmptyIntegral
import Papers.WP.Proof.Local.TwoRootKernelUpper.Integrated

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.FullPairPhysical
open WP.External WP.V5.Local WP.V5.GenuineChildCut WP.V5.RawFibre WP.V5.SourceSlotRealization
open WP.V5.CutEdgeReindex WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible
open WP.V5.Stage1.JointPositiveKernel
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)

/-- Literal exterior allocation integrals in every original edge order. -/
def orderedExteriorIntegral (g n r M k1 k2:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:SlotPattern (k1+k2),
    ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      ∑'e:Fin r≃Fin (Fintype.card p.Edge),∫⁻x:PositiveLengths r,
        admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q*∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox r W)

/-- Literal b=0 allocation integrals, with exactly two genus indices. -/
def orderedEmptyIntegral (g n r M k1 k2:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
    ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),∫⁻x:PositiveLengths r,
      emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q*
        ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W)

/-- Complete slot-normalized allocation integrals BEFORE edge-rank cancellation. -/
def orderedAllocationIntegral (g n r M:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (orderedExteriorIntegral F g n r M k1 k2 W R S hR hS j k hj hk f q+
       orderedEmptyIntegral F g n r M k1 k2 W R S hR hS j k hj hk f q)

/-- Exterior integrals on ONE canonical physical edge array per pattern. -/
def canonicalExteriorIntegral (g n M k1 k2:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:SlotPattern (k1+k2),
    ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      ∫⁻x:PositiveLengths (Fintype.card p.Edge),
        admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q*
          ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)

/-- Genuine b=0 integrals on ONE canonical physical edge array per pattern. -/
def canonicalEmptyIntegral (g n M k1 k2:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
    ∫⁻x:PositiveLengths (Fintype.card (EmptyPair p.val)),
      emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs (Equiv.refl _) g M x R S hR hS j k hj hk f q*
        ∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (EmptyPair p.val)) W)

/-- The full explicit canonical physical-coordinate formula. Both slot
factorials and every original allocation are retained; no law is a field. -/
def canonicalAllocationIntegral (g n M:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (canonicalExteriorIntegral F g n M k1 k2 W R S hR hS j k hj hk f q+
       canonicalEmptyIntegral F g n M k1 k2 W R S hR hS j k hj hk f q)

end WP.V5.Stage1.FullPairPhysical
