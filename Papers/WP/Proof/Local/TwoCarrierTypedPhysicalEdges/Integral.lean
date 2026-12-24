import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Tonelli

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedEdges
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
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
   F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
     signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
       R j (extendWindowTest f.val))

include hF in
/-- Exact actual Tonelli for the complete typed allocation, including
both independent genus coordinates of the empty-complement sector. -/
theorem integral_typed_allocation (g n r M k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (W R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻x:PositiveLengths r,
      WP.V5.Stage1.PairTypedWP.typedAllocationSum F g n r M k1 k2 tg ta x R S hR hS j k hj hk f q*
        ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
    orderedAllocationIntegral F g n r M k1 k2 tg ta W R S hR hS j k hj hk f q:=by
  let O:PositiveLengths r→ℝ≥0∞:=fun x=>∑'p:SlotPattern (k1+k2),
    ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      ∑'e:Fin r≃Fin (Fintype.card p.Edge),
        if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
          admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0
  let E:PositiveLengths r→ℝ≥0∞:=fun x=>∑'p:EmptyPatternIndex (k1+k2),
    ∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
      if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
        emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q else 0
  let J:PositiveLengths r→ℝ≥0∞:=fun x=>∏i,ENNReal.ofReal (x.val i)
  let c:ℝ≥0∞:=((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹
  have hJ:Measurable J:=Finset.measurable_prod _
    (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  have hmO:Measurable O:=Measurable.tsum (fun p=>Measurable.tsum (fun a=>Measurable.tsum
    (fun e=>measurable_typed_exterior_kernel W0 S0 F hF g M p a e tg ta R S hR hS j k hj hk f q)))
  have hmE:Measurable E:=Measurable.tsum (fun p=>Measurable.tsum (fun h0=>Measurable.tsum
    (fun h1=>Measurable.tsum (fun cs=>Measurable.tsum (fun e=>
      measurable_typed_empty_kernel W0 S0 F hF p.val p.property h0 h1 cs e tg ta g M R S hR hS j k hj hk f q)))))
  change (∫⁻x:PositiveLengths r,(c*(O x+E x))*J x
    ∂positiveLengthMeasure.restrict (physicalBox r W))=_
  calc
    _=c*(∫⁻x:PositiveLengths r,(O x+E x)*J x
        ∂positiveLengthMeasure.restrict (physicalBox r W)):=by
      simp only [mul_assoc]
      exact lintegral_const_mul _ (((hmO.add hmE).mul hJ))
    _=c*((∫⁻x:PositiveLengths r,O x*J x ∂positiveLengthMeasure.restrict (physicalBox r W))+
      ∫⁻x:PositiveLengths r,E x*J x ∂positiveLengthMeasure.restrict (physicalBox r W)):=by
      apply congrArg (fun z:ℝ≥0∞=>c*z)
      simp_rw [add_mul]
      exact lintegral_add_left (hmO.mul hJ) _
    _=_:=by
      unfold orderedAllocationIntegral
      apply congrArg (fun z:ℝ≥0∞=>c*z)
      apply congrArg₂ (fun a b:ℝ≥0∞=>a+b)
      · simpa only [O,J,orderedExteriorIntegral,tsum_fintype] using
          integral_typed_exterior_kernel_sum W0 S0 F hF g M (n:=n) (r:=r) (k1:=k1) (k2:=k2)
            tg ta W R S hR hS j k hj hk f q
      · simpa only [E,J,orderedEmptyIntegral,tsum_fintype] using
          integral_typed_empty_kernel_sum W0 S0 F hF g M (n:=n) (r:=r) (k1:=k1) (k2:=k2)
            tg ta W R S hR hS j k hj hk f q

end WP.V5.Stage1.PairTypedEdges
