import Papers.WP.Proof.Local.TwoCarrierUncappedHistogram.Source
import Papers.WP.Proof.Local.TwoCarrierSignedKernels.Exterior
import Papers.WP.Proof.Local.TwoCarrierSignedKernels.Empty
import Papers.WP.Proof.Local.TwoCarrierTypedSigned.FourPartsAE

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairTypedSigned
open WP.External WP.Critical WP.V5.Local WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.FullJointMatching WP.V5.Stage1.PairTypedEdges
open WP.V5.Stage1.PairUncappedHist WP.V5.Stage1.PairSignedKernel

abbrev ExteriorIndex (n k1 k2:ℕ):=
  Σp:SlotPattern (k1+k2),Σ_h:Fin (Fintype.card (Vertex p)+1)→ℕ,
    {a:Fin (Fintype.card (Vertex p)+1)→₀ℕ // a∈Finset.finsuppAntidiag Finset.univ n}

abbrev EmptyIndex (n k1 k2:ℕ):=
  Σ_p:EmptyPatternIndex (k1+k2),Σ_h0:ℕ,Σ_h1:ℕ,
    {a:Fin 2→₀ℕ // a∈Finset.finsuppAntidiag Finset.univ n}

abbrev PrintedIndex (n k1 k2:ℕ):=ExteriorIndex n k1 k2 ⊕ EmptyIndex n k1 k2

abbrev edgeCount {n k1 k2:ℕ}:PrintedIndex n k1 k2→ℕ
  | .inl t=>Fintype.card t.1.Edge
  | .inr t=>Fintype.card (EmptyPair t.1.val)

/-- Probability, TWO ordered slot factorials, and the literal complete
root/exterior cusp histogram multinomial, each exactly once. -/
def coefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(g n k1 k2:ℕ):
    PrintedIndex n k1 k2→ℝ≥0∞
  | .inl t=>
    let p:=t.1
    let a:=t.2.2.val
    (ENNReal.ofReal (cuspVolume G g n))⁻¹*
    (((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹)*
    ((n.factorial:ℝ≥0∞)/(((a (selectedRoots p 0)).factorial:ℝ≥0∞)*
      ((a (selectedRoots p 1)).factorial:ℝ≥0∞)*
      ∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),((a v).factorial:ℝ≥0∞)))
  | .inr t=>
    let a:=t.2.2.2.val
    (ENNReal.ofReal (cuspVolume G g n))⁻¹*
    (((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹)*
    ((n.factorial:ℝ≥0∞)/(((a 0).factorial:ℝ≥0∞)*((a 1).factorial:ℝ≥0∞)))

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 (g n k1 k2:ℕ)(tg ta:Fin 2→ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)
 (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k)

def printedNNTerm (i:PrintedIndex n k1 k2):PositiveLengths (edgeCount i)→ℝ≥0∞:=by
  cases i with
  | inl t=>
    exact fun y=>coefficient G g n k1 k2 (.inl t)*
      ((if ExteriorTypes t.1 t.2.1 t.2.2.val tg ta then
        uncappedHistogramKernel F g t.1 (Equiv.refl _) t.2.1 t.2.2.val y R S hR hS j k hj hk f q
        else 0)*∏e,ENNReal.ofReal (y.val e))
  | inr t=>
    exact fun y=>coefficient G g n k1 k2 (.inr t)*
      ((if EmptyTypes t.2.1 t.2.2.1 t.2.2.2.val tg ta then
        uncappedEmptyHistogramKernel F t.1.val t.1.property t.2.1 t.2.2.1 t.2.2.2.val
          (Equiv.refl _) g y R S hR hS j k hj hk f q else 0)*∏e,ENNReal.ofReal (y.val e))

/-- Literal signed I_f I_q on the SAME coupled physical lengths.
Only actual stable/connected/Euler and fixed-type constraints remain. -/
def printedSignedTerm (i:PrintedIndex n k1 k2):PositiveLengths (edgeCount i)→ℝ:=by
  cases i with
  | inl t=>
    let p:=t.1
    let h:=t.2.1
    let a:=t.2.2.val
    exact fun y=>(coefficient G g n k1 k2 (.inl t)).toReal*
      ((if ExteriorTypes p h a tg ta ∧
          (∀v,WP.Stable (h v) ((twoRootSkeleton p (Equiv.refl _)).degree v+a v)) ∧
          (twoRootSkeleton p (Equiv.refl _)).Connected ∧
          (∑v,h v)+Fintype.card p.Edge+1=g+(Fintype.card (Vertex p)+1) then
        histogramSignedKernel F p (Equiv.refl _) h a y R S hR hS j k hj hk f q else 0)*
        (∏e,ENNReal.ofReal (y.val e)).toReal)
  | inr t=>
    let p:=t.1
    let h:Fin 2→ℕ:=fun i=>if i=0 then t.2.1 else t.2.2.1
    let a:=t.2.2.2.val
    exact fun y=>(coefficient G g n k1 k2 (.inr t)).toReal*
      ((if EmptyTypes t.2.1 t.2.2.1 a tg ta ∧
          (∀v,WP.Stable (h v) ((emptySkeleton p.val p.property (Equiv.refl _)).degree v+a v)) ∧
          (emptySkeleton p.val p.property (Equiv.refl _)).Connected ∧
          (∑v,h v)+Fintype.card (EmptyPair p.val)+1=g+2 then
        WP.V5.Stage1.FullPairSource.emptySignedKernel F p.val p.property t.2.1 t.2.2.1 (a 0) (a 1) y
          R S hR hS j k hj hk f q else 0)*(∏e,ENNReal.ofReal (y.val e)).toReal)

def signedPrintedIntegral:ℝ:=
  ∑'i:PrintedIndex n k1 k2,∫y,printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y
    ∂positiveLengthMeasure

end WP.V5.Stage1.PairTypedSigned
