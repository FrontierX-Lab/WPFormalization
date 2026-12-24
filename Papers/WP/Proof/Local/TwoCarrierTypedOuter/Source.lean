import Papers.WP.Proof.Local.TwoCarrierTypedOuter.Fubini
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedOuter
open WP.V5.Stage1.JointPositiveKernel
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Stage1.PairFixedTypes WP.V5.Stage1.PairHistogram WP.V5.Stage1.PairKernelUpper
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible WP.V5.CutEdgeReindex
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)
open WP.V5.Stage1.PairTypedSigned
/-- The actual printed two-carrier moment with the complete genus/cusp
sum inside the physical outer integral. ONE actual F/hRep is constructed
before ALL windows, ordered geometric types, genera and signed tests. -/
theorem exists_actual_fixed_types_nested_signed_probability:
    ∃F:FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
        (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      (∀(_T:MulticurveTopology.{u,v,w,z} G H)
        (g n:ℕ)(hs:WP.Stable g n)(_h11:(g,n)≠(1,1))(_h20:(g,n)≠(2,0))
        (k1 k2:ℕ)(tg ta:Fin 2→ℕ)
        (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
        (f:BorelWindowTest R j)(q:BorelWindowTest S k),
      let beta:=sourceCuspEquiv W0 g n hs
      Integrable (originalTypedSignedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
        (extendWindowTest f.val) (extendWindowTest q.val)) (wpProbability G g n) ∧
      ((∑'i:PrintedIndex n k1 k2,∫⁻y,‖printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y‖ₑ
        ∂positiveLengthMeasure)≠⊤) ∧
      (∀p:SlotPattern (k1+k2),Integrable (fun y:PositiveLengths (Fintype.card p.Edge)=>∑'t:ExteriorInner n p,
        printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y) positiveLengthMeasure) ∧
      (∀p:EmptyPatternIndex (k1+k2),Integrable (fun y:PositiveLengths (Fintype.card (EmptyPair p.val))=>∑'t:EmptyInner n,
        printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inr ⟨p,t⟩) y) positiveLengthMeasure) ∧
      (∫X,originalTypedSignedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
        (extendWindowTest f.val) (extendWindowTest q.val) X ∂wpProbability G g n)=
        nestedPrintedIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q):=by
  obtain ⟨F,hRep,hAll⟩:=WP.V5.Stage1.PairTypedSigned.exists_actual_fixed_types_signed_whole.{u,v,w,z} W0 S0
  refine ⟨F,hRep,?_⟩
  intro T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  have hA:=hAll T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  have hB:=actual_signed_absolute_L1_series W0 S0 F hRep T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  have hO:=actual_integral_series_eq_nested W0 S0 F hRep T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  exact ⟨hA.1,hB,hO.1,hO.2.1,hA.2.2.2.trans hO.2.2⟩

end WP.V5.Stage1.PairTypedOuter
