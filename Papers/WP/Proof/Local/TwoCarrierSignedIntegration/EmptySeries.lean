import Papers.WP.Proof.Local.TwoCarrierSignedIntegration.Measurable
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairSignedIntegral
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible WP.V5.CutEdgeReindex
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
   F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
     signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
       R j (extendWindowTest f.val))










open WP.V5.Stage1.PairWhole
open WP.Critical WP.V5.Stage1.PairHistogram WP.V5.Stage1.FullPairPhysical
include hF in
/-- The b=0 flat integral has TWO independent genus sums and no
extraneous exterior-volume or factor-two contribution. -/
theorem empty_inner_NN_series (g n M:ℕ)(k1 k2:Fin (M+3))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑'p:EmptyPatternIndex (k1.val+k2.val),∑'h0:ℕ,∑'h1:ℕ,
      ∑'a:{a:Fin 2→₀ℕ // a∈Finset.finsuppAntidiag Finset.univ n},
        ∫⁻y:PositiveLengths (Fintype.card (EmptyPair p.val)),printedNNTerm F g n M R S hR hS j k hj hk f q (.inr ⟨k1,k2,p,h0,h1,a⟩) y ∂positiveLengthMeasure)=
    (ENNReal.ofReal (cuspVolume G g n))⁻¹*
      (((k1.val.factorial:ℝ≥0∞)*(k2.val.factorial:ℝ≥0∞))⁻¹*
        wholePrintedEmptyIntegral F g n M k1.val k2.val R S hR hS j k hj hk f q):=by
  unfold wholePrintedEmptyIntegral
  rw [←mul_assoc,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro h0
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro h1
  rw [Finset.mul_sum]
  rw [←Finset.tsum_subtype (Finset.finsuppAntidiag Finset.univ n)]
  apply tsum_congr
  intro a
  have hK:=measurable_empty_histogram_kernel W0 S0 F hF p.val p.property h0 h1 a.val
    ((Finset.mem_finsuppAntidiag'.mp a.property).1) (Equiv.refl _) g M R S hR hS j k hj hk f q
  have hJ:Measurable (fun y:PositiveLengths (Fintype.card (EmptyPair p.val))=>∏e,ENNReal.ofReal (y.val e)):=
    Finset.measurable_prod _ (fun e _=>((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal)
  dsimp only [printedNNTerm,termCoefficient,termEdgeCount]
  exact (lintegral_const_mul _ (hK.mul hJ)).trans (mul_assoc _ _ _)

end WP.V5.Stage1.PairSignedIntegral
