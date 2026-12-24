import Papers.WP.Proof.Local.TwoCarrierTypedOuter.Bound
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
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
   F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
     signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
       R j (extendWindowTest f.val))

open WP.V5.Stage1.PairTypedEdges WP.V5.Stage1.PairUncappedHist
open WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.PairSigned WP.V5.Stage1.PairTypedWP
open WP.V5.Stage1.PairTypedSigned
/-- Absolute L1 control also proves genuine integrability of the
pointwise internal series, ruling out a Bochner default. -/
theorem integrable_internal_series {I X:Type*}[Countable I][MeasurableSpace X]
    (mu:Measure X)(K:I→X→ℝ)(hK:∀i,Integrable (K i) mu)
    (hAbs:(∑'i,∫⁻x,‖K i x‖ₑ ∂mu)≠⊤):
    Integrable (fun x=>∑'i,K i x) mu:=by
  refine ⟨(AEMeasurable.tsum (fun i=>(hK i).aemeasurable)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  apply lt_of_le_of_lt (lintegral_mono (fun _=>enorm_tsum_le_tsum_enorm))
  rw [lintegral_tsum (fun i=>(hK i).aemeasurable.enorm)]
  exact lt_top_iff_ne_top.mpr hAbs

abbrev ExteriorInner (n:ℕ){k1 k2:ℕ}(p:SlotPattern (k1+k2)):=
  Σ_h:Fin (Fintype.card (Vertex p)+1)→ℕ,
    {a:Fin (Fintype.card (Vertex p)+1)→₀ℕ // a∈Finset.finsuppAntidiag Finset.univ n}

abbrev EmptyInner (n:ℕ):=Σ_h0:ℕ,Σ_h1:ℕ,
  {a:Fin 2→₀ℕ // a∈Finset.finsuppAntidiag Finset.univ n}

/-- The printed order: first actual pattern, then physical edge
integration with the COMPLETE genus/cusp histogram sum INSIDE it. -/
def nestedPrintedIntegral (g n k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ:=
  (∑'p:SlotPattern (k1+k2),∫y:PositiveLengths (Fintype.card p.Edge),∑'t:ExteriorInner n p,
    printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y ∂positiveLengthMeasure)+
  (∑'p:EmptyPatternIndex (k1+k2),∫y:PositiveLengths (Fintype.card (EmptyPair p.val)),∑'t:EmptyInner n,
    printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inr ⟨p,t⟩) y ∂positiveLengthMeasure)

include hF in
/-- Actual L1 supplies the inner-series integration exchange on BOTH
sectors. Shared seams stay on the same physical edge measure. -/
theorem actual_integral_series_eq_nested
    (T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hs:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∀p:SlotPattern (k1+k2),Integrable (fun y:PositiveLengths (Fintype.card p.Edge)=>∑'t:ExteriorInner n p,
      printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y) positiveLengthMeasure) ∧
    (∀p:EmptyPatternIndex (k1+k2),Integrable (fun y:PositiveLengths (Fintype.card (EmptyPair p.val))=>∑'t:EmptyInner n,
      printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inr ⟨p,t⟩) y) positiveLengthMeasure) ∧
    signedPrintedIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q=
      nestedPrintedIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q:=by
  have hAbs:=actual_signed_absolute_L1_series W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  have hSigned:=actual_signed_integral_series W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  have hiExt(p:SlotPattern (k1+k2)):Function.Injective (fun t:ExteriorInner n p=>(.inl ⟨p,t⟩:PrintedIndex n k1 k2)):=by
    intro x y hh
    simpa only [Sum.inl.injEq,Sigma.mk.inj_iff,heq_eq_eq,true_and] using hh
  have hiEmpty(p:EmptyPatternIndex (k1+k2)):Function.Injective (fun t:EmptyInner n=>(.inr ⟨p,t⟩:PrintedIndex n k1 k2)):=by
    intro x y hh
    simpa only [Sum.inr.injEq,Sigma.mk.inj_iff,heq_eq_eq,true_and] using hh
  have hAE(p:SlotPattern (k1+k2)):
      (∑'t:ExteriorInner n p,∫⁻y,‖printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y‖ₑ
        ∂positiveLengthMeasure)≠⊤:=
    ne_top_of_le_ne_top hAbs (ENNReal.tsum_comp_le_tsum_of_injective (hiExt p) (fun i:PrintedIndex n k1 k2=>∫⁻y,‖printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y‖ₑ ∂positiveLengthMeasure))
  have hAZ(p:EmptyPatternIndex (k1+k2)):
      (∑'t:EmptyInner n,∫⁻y,‖printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inr ⟨p,t⟩) y‖ₑ
        ∂positiveLengthMeasure)≠⊤:=
    ne_top_of_le_ne_top hAbs (ENNReal.tsum_comp_le_tsum_of_injective (hiEmpty p) (fun i:PrintedIndex n k1 k2=>∫⁻y,‖printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y‖ₑ ∂positiveLengthMeasure))
  refine ⟨?_,?_,?_⟩
  · intro p
    exact integrable_internal_series _ _ (fun t=>hSigned.1 (.inl ⟨p,t⟩)) (hAE p)
  · intro p
    exact integrable_internal_series _ _ (fun t=>hSigned.1 (.inr ⟨p,t⟩)) (hAZ p)
  · let J:PrintedIndex n k1 k2→ℝ:=fun i=>∫y,
      printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y ∂positiveLengthMeasure
    have hJ:Summable J:=hSigned.2.1
    have he:Summable (fun t:ExteriorIndex n k1 k2=>J (.inl t)):=hJ.comp_injective Sum.inl_injective
    have hz:Summable (fun t:EmptyIndex n k1 k2=>J (.inr t)):=hJ.comp_injective Sum.inr_injective
    change (∑'i,J i)=_
    calc
      _=(∑'t:ExteriorIndex n k1 k2,J (.inl t))+(∑'t:EmptyIndex n k1 k2,J (.inr t)):=he.tsum_sum hz
      _=(∑'p:SlotPattern (k1+k2),∑'t:ExteriorInner n p,J (.inl ⟨p,t⟩))+
          (∑'p:EmptyPatternIndex (k1+k2),∑'t:EmptyInner n,J (.inr ⟨p,t⟩)):=
        congrArg₂ (fun a b:ℝ=>a+b) he.tsum_sigma hz.tsum_sigma
      _=_:=by
        apply congrArg₂ (fun a b:ℝ=>a+b)
        · apply tsum_congr
          intro p
          exact (integral_tsum
            (μ:=(positiveLengthMeasure:Measure (PositiveLengths (Fintype.card p.Edge))))
            (f:=fun (t:ExteriorInner n p)(y:PositiveLengths (Fintype.card p.Edge))=>
              printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y)
            (fun t=>(hSigned.1 (.inl ⟨p,t⟩)).1) (hAE p)).symm
        · apply tsum_congr
          intro p
          exact (integral_tsum
            (μ:=(positiveLengthMeasure:Measure (PositiveLengths (Fintype.card (EmptyPair p.val)))))
            (f:=fun (t:EmptyInner n)(y:PositiveLengths (Fintype.card (EmptyPair p.val)))=>
              printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inr ⟨p,t⟩) y)
            (fun t=>(hSigned.1 (.inr ⟨p,t⟩)).1) (hAZ p)).symm

end WP.V5.Stage1.PairTypedOuter
