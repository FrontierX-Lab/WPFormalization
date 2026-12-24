import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Integral
import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Normalize
import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.HistogramIntegral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedEdges
open WP.V5.CutEdgeReindex
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.PairTypedWP
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.FullJointMatching WP.V5.SourceUnbox
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
/-- Original physical rank/edge integration equals its literal printed
cusp-histogram integral, with no extra rank count or orbit factor. -/
theorem actual_outer_typed_integrals_printed (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (W R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∫⁻x:PositiveLengths r,typedAllocationSum F g n r M k1 k2 tg ta x R S hR hS j k hj hk f q*
        ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
    printedAllocationIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q:=by
  calc
    _=∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      orderedAllocationIntegral F g n r M k1 k2 tg ta W R S hR hS j k hj hk f q:=by
      apply Finset.sum_congr rfl
      intro r _hr
      exact congrArg (fun z:ℝ≥0∞=>(r.factorial:ℝ≥0∞)⁻¹*z)
        (integral_typed_allocation W0 S0 F hF g n r M k1 k2 tg ta W R S hR hS j k hj hk f q)
    _=canonicalAllocationIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q:=
      full_ordered_to_canonical F g n M k1 k2 tg ta W R S hR hS j k hj hk f q
    _=_:=canonical_allocation_eq_printed W0 S0 F hF g n M k1 k2 tg ta W R S hR hS j k hj hk f q

include hF in
/-- Original actual geometrically typed WP moment equals the exact
printed multinomial formula in ONE common physical edge array. -/
theorem original_typed_WP_eq_printed_box (T:MulticurveTopology.{u,v,w,z} G H)
    (g n:ℕ)(hs:WP.Stable g n)
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (hLabels:SourceLabelsAgree A hcA beta W0 hs)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻X,originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂G.wpMeasure g n (fun _=>0))=
    printedAllocationIntegral F g n (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta
      (DisjointSourceWindow.pairCurveWindow R S j k) R S hR hS j k hj hk f q:=by
  have h:=original_typed_WP_eq_allocation W0 S0 F hF T g n hs beta hLabels h11 h20
    k1 k2 tg ta R S hR hS j k hj hk f q
  exact h.2.trans (actual_outer_typed_integrals_printed W0 S0 F hF g n
    (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta
    (DisjointSourceWindow.pairCurveWindow R S j k) R S hR hS j k hj hk f q)

include hF in
/-- Exact WP PROBABILITY normalization contributes ONE inverse cusp
volume, in addition to the TWO ordered slot factorials already printed. -/
theorem original_typed_probability_eq_printed_box (T:MulticurveTopology.{u,v,w,z} G H)
    (g n:ℕ)(hs:WP.Stable g n)
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (hLabels:SourceLabelsAgree A hcA beta W0 hs)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻X,originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂wpProbability G g n)=
    (ENNReal.ofReal (cuspVolume G g n))⁻¹*
      printedAllocationIntegral F g n (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta
        (DisjointSourceWindow.pairCurveWindow R S j k) R S hR hS j k hj hk f q:=by
  have hm:G.wpMeasure g n (fun _=>0) univ=ENNReal.ofReal (cuspVolume G g n):=
    (ENNReal.ofReal_toReal (G.finite_volume g n (fun _=>0) hs (fun _=>le_rfl))).symm
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,hm,
    original_typed_WP_eq_printed_box W0 S0 F hF T g n hs beta hLabels h11 h20
      k1 k2 tg ta R S hR hS j k hj hk f q]

end WP.V5.Stage1.PairTypedEdges
