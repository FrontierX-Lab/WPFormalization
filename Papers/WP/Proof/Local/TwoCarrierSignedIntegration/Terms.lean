import Papers.WP.Proof.Local.TwoCarrierSignedKernels.Guarded
import Papers.WP.Proof.Local.TwoCarrierSignedIntegration.FourParts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairSignedIntegral
open WP.External WP.Critical WP.V5.Local WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.SourceUnbox WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairHistogram WP.V5.Stage1.PairSignedKernel

/-- Exact dependent index of the original exterior printed sum. The
individual cusp histogram is feasible, not a new allocation assumption. -/
abbrev ExteriorTermIndex (n M:ℕ):=
  Σk1:Fin (M+3),Σk2:Fin (M+3),Σp:SlotPattern (k1.val+k2.val),
    Σ_h:Fin (Fintype.card (Vertex p)+1)→ℕ,
      {a:Fin (Fintype.card (Vertex p)+1)→₀ℕ // a∈Finset.finsuppAntidiag Finset.univ n}

/-- Independent two-root genera in the genuine b=0 branch. -/
abbrev EmptyTermIndex (n M:ℕ):=
  Σk1:Fin (M+3),Σk2:Fin (M+3),Σ_p:EmptyPatternIndex (k1.val+k2.val),
    Σ_h0:ℕ,Σ_h1:ℕ,{a:Fin 2→₀ℕ // a∈Finset.finsuppAntidiag Finset.univ n}

abbrev PrintedTermIndex (n M:ℕ):=ExteriorTermIndex n M ⊕ EmptyTermIndex n M

abbrev termEdgeCount {n M:ℕ}:PrintedTermIndex n M→ℕ
  | .inl t=>Fintype.card t.2.2.1.Edge
  | .inr t=>Fintype.card (EmptyPair t.2.2.1.val)

/-- ALL original normalizing factors, exactly once per canonical code. -/
def termCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(g n M:ℕ):
    PrintedTermIndex n M→ℝ≥0∞
  | .inl t=>
    let p:=t.2.2.1
    let a:=t.2.2.2.2.val
    (ENNReal.ofReal (cuspVolume G g n))⁻¹*
    (((t.1.val.factorial:ℝ≥0∞)*(t.2.1.val.factorial:ℝ≥0∞))⁻¹)*
    ((n.factorial:ℝ≥0∞)/(((a (selectedRoots p 0)).factorial:ℝ≥0∞)*
      ((a (selectedRoots p 1)).factorial:ℝ≥0∞)*
      ∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),((a v).factorial:ℝ≥0∞)))
  | .inr t=>
    let a:=t.2.2.2.2.2.val
    (ENNReal.ofReal (cuspVolume G g n))⁻¹*
    (((t.1.val.factorial:ℝ≥0∞)*(t.2.1.val.factorial:ℝ≥0∞))⁻¹)*
    ((n.factorial:ℝ≥0∞)/(((a 0).factorial:ℝ≥0∞)*((a 1).factorial:ℝ≥0∞)))

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 (g n M:ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- Same common edge array and original ONE Jacobian for each NN term. -/
def printedNNTerm (i:PrintedTermIndex n M):PositiveLengths (termEdgeCount i)→ℝ≥0∞:=by
  cases i with
  | inl t=>
    let p:=t.2.2.1
    let h:=t.2.2.2.1
    let a:=t.2.2.2.2.val
    exact fun y=>termCoefficient G g n M (.inl t)*
      (histogramAdmissiblePositiveKernel F g M p (Equiv.refl _) h a y R S hR hS j k hj hk f q*
        ∏e,ENNReal.ofReal (y.val e))
  | inr t=>
    let p:=t.2.2.1
    let h0:=t.2.2.2.1
    let h1:=t.2.2.2.2.1
    let a:=t.2.2.2.2.2.val
    exact fun y=>termCoefficient G g n M (.inr t)*
      (emptyHistogramAdmissibleKernel F p.val p.property h0 h1 a (Equiv.refl _) g M y R S hR hS j k hj hk f q*
        ∏e,ENNReal.ofReal (y.val e))

/-- The literal single SIGNED I_f I_q integrand, with the original
complementary volumes, common physical coordinates and normalizers. -/
def printedSignedTerm (i:PrintedTermIndex n M):PositiveLengths (termEdgeCount i)→ℝ:=by
  cases i with
  | inl t=>
    let p:=t.2.2.1
    let h:=t.2.2.2.1
    let a:=t.2.2.2.2.val
    exact fun y=>(termCoefficient G g n M (.inl t)).toReal*
      (histogramSignedAdmissibleKernel F g M p (Equiv.refl _) h a y R S hR hS j k hj hk f q*
        (∏e,ENNReal.ofReal (y.val e)).toReal)
  | inr t=>
    let p:=t.2.2.1
    let h0:=t.2.2.2.1
    let h1:=t.2.2.2.2.1
    let a:=t.2.2.2.2.2.val
    exact fun y=>(termCoefficient G g n M (.inr t)).toReal*
      (emptyHistogramSignedAdmissibleKernel F p.val p.property h0 h1 a (Equiv.refl _) g M y R S hR hS j k hj hk f q*
        (∏e,ENNReal.ofReal (y.val e)).toReal)

/-- The actual all-code signed integral series; absolute convergence is
proved by the later actual four-moment consumer, not stipulated here. -/
def signedPrintedIntegral:ℝ:=
  ∑'i:PrintedTermIndex n M,∫y,printedSignedTerm F g n M R S hR hS j k hj hk f q i y ∂positiveLengthMeasure

end WP.V5.Stage1.PairSignedIntegral
