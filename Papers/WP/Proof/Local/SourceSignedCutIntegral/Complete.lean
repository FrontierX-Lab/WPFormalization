import Papers.WP.Proof.Local.SourceSignedCutIntegral.Source

/-! Genuine signed Bochner WP expansion on actual cut descriptors. The
original bounded-window source supplies every global finiteness condition.
The later nominal-pattern/genus/cusp reindexing remains separate OWN work. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SignedCutIntegral
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.SignedWP
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSlots WP.V5.CutRootWP
open WP.V5.NativeRootBudget WP.V5.Stage1.TrueCutRecording WP.V5.OuterSigned
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
  {A:AmbientRealization H}{hc:CompleteAmbient A}{SB:SourceBundle A hc}
  (W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)(F:FibreFamily G)
  (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
    (R0:ℝ)(hR0:0≤R0)(j0:ℕ)(hj0:0<j0)(f:BorelWindowTest R0 j0)
    (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
    F a b st L hL R0 hR0 j0 hj0 f
      ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
        R0 j0 (extendWindowTest f.val))
  (T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hg:WP.Stable g n)
  (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
  (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)

include hF hg h11 h20 in
theorem caseNN_positive_measurable (f:BorelWindowTest R j)(q:CutCase T g n R j) :
    Measurable (caseNN F T g n R hR j hj hLarge (positiveTest f) q) := by
  let beta:=sourceCuspEquiv W0 g n hg
  have hLabels:SourceLabelsAgree A hc beta W0 hg:=fun X i=>sourceCuspEquiv_labels W0 g n hg X i
  let fp:=fun a=>ENNReal.ofReal (extendWindowTest f.val a)
  have hfp:Measurable fp:=(measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  obtain ⟨_family,_hFamily,hLaw⟩:=actual_ordered_root_wp_integration (SB:=SB) A T hc W0 S beta hg
    (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) hLabels h11 h20 (r:=q.1.val)
  have hm:=(hLaw R hR j fp hfp).2.1 q.2
  have he:(fun x:PositiveLengths q.1.val=>
      ∫⁻Y:PieceTuple (G:=G) (T.cut q.2) x.val,
        rawSlotValue F (T.cut q.2) (T.cut_stable q.2) (rootCap R j) g
          (T.cut_connected q.2) (T.cut_euler q.2) hLarge R hR j hj (positiveTest f) x Y
            ∂pieceWP (G:=G) (T.cut q.2) x.val)=
      (fun x:PositiveLengths q.1.val=>
        ∫⁻Y:PieceTuple (G:=G) (T.cut q.2) x.val,
          carrierObservable W0 S (T.cut q.2) (T.cut_stable q.2) (rootCap R j) R j fp hfp
            ⟨x,Y⟩ ∂pieceWP (G:=G) (T.cut q.2) x.val):=by
    funext x
    apply lintegral_congr
    intro Y
    exact (rawSlotValue_positive_eq W0 S F hF (T.cut q.2) (T.cut_stable q.2)
      (rootCap R j) g (T.cut_connected q.2) (T.cut_euler q.2) hLarge R hR j hj f x Y).trans
      (congrFun (patternCarrierObservable_eq W0 S (T.cut q.2) (T.cut_stable q.2)
        (rootCap R j) g (T.cut_connected q.2) (T.cut_euler q.2) hLarge R j fp hfp) ⟨x,Y⟩)
  have hInner:Measurable (fun x:PositiveLengths q.1.val=>
      ∫⁻Y:PieceTuple (G:=G) (T.cut q.2) x.val,
        rawSlotValue F (T.cut q.2) (T.cut_stable q.2) (rootCap R j) g
          (T.cut_connected q.2) (T.cut_euler q.2) hLarge R hR j hj (positiveTest f) x Y
            ∂pieceWP (G:=G) (T.cut q.2) x.val):=by
    rw [he]
    exact hm
  have hJac:Measurable (fun x:PositiveLengths q.1.val=>∏e,ENNReal.ofReal (x.val e)):=by
    apply Finset.measurable_prod
    intro e _he
    exact ((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal
  exact measurable_const.mul (hInner.mul hJac)

/-- The actual signed source expectation is a finite sum of genuine
Bochner integrals of the ROOT WP fibre integral times all OTHER child
volumes and ONE physical Jacobian. Absolute integrability of EVERY case
is produced. This keeps actual descriptors/compatible slots; no nominal
allocation or cusp-first vector equivalence is asserted by this theorem. -/
theorem exists_actual_source_signed_cut_integrals :
    ∃F:FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
        (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f
          ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀(T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hg:WP.Stable g n),
        (g,n)≠(1,1)→(g,n)≠(2,0)→
        ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(_hLarge:rootCap R j+2<g)(f:BorelWindowTest R j),
        (∀q:CutCase T g n R j,
          Integrable (caseSigned F T g n R hR j hj f q) (caseMeasure T g n R j q)) ∧
        (∫X,sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n hg X)
          R j (extendWindowTest f.val) ∂G.wpMeasure g n (fun _=>0))=
          ∑q:CutCase T g n R j,∫x,caseSigned F T g n R hR j hj f q x
            ∂caseMeasure T g n R j q := by
  obtain ⟨F,hRep,hRaw⟩:=exists_actual_signed_wp_slot_formula W0 S
  refine ⟨F,hRep,?_⟩
  intro T g n hg h11 h20 R hR j hj hLarge f
  have hLaw:=hRaw T g n hg h11 h20 R hR j hj hLarge f
  have hp:∀q:CutCase T g n R j,Measurable
      (caseNN F T g n R hR j hj hLarge (positiveTest f) q):=
    caseNN_positive_measurable W0 S F hRep T g n hg h11 h20 R hR j hj hLarge f
  have hn:∀q:CutCase T g n R j,Measurable
      (caseNN F T g n R hR j hj hLarge (negativeTest f) q):=
    caseNN_positive_measurable W0 S F hRep T g n hg h11 h20 R hR j hj hLarge (negateTest f)
  have hpf:(∑q:CutCase T g n R j,∫⁻x,
      caseNN F T g n R hR j hj hLarge (positiveTest f) q x ∂caseMeasure T g n R j q)≠⊤:=by
    rw [case_sum_eq_rawSlotIntegral]
    exact hLaw.1
  have hnf:(∑q:CutCase T g n R j,∫⁻x,
      caseNN F T g n R hR j hj hLarge (negativeTest f) q x ∂caseMeasure T g n R j q)≠⊤:=by
    rw [case_sum_eq_rawSlotIntegral]
    exact hLaw.2.1
  have hSum:=finite_NN_signed_parts (caseMeasure T g n R j)
    (caseNN F T g n R hR j hj hLarge (positiveTest f))
    (caseNN F T g n R hR j hj hLarge (negativeTest f)) hp hn hpf hnf
  have he(q:CutCase T g n R j)(x:PositiveLengths q.1.val):
      caseSigned F T g n R hR j hj f q x=
        (caseNN F T g n R hR j hj hLarge (positiveTest f) q x).toReal-
        (caseNN F T g n R hR j hj hLarge (negativeTest f) q x).toReal:=
    caseSigned_eq_NN_parts F T g n R hR j hj hLarge W0 S hRep f q x
  refine ⟨fun q=>(hSum.1 q).congr (Filter.Eventually.of_forall (fun x=>(he q x).symm)),?_⟩
  calc
    _=(rawSlotIntegral F T g n R hR j hj hLarge (positiveTest f)).toReal-
      (rawSlotIntegral F T g n R hR j hj hLarge (negativeTest f)).toReal:=hLaw.2.2
    _=(∑q:CutCase T g n R j,∫⁻x,caseNN F T g n R hR j hj hLarge (positiveTest f) q x
        ∂caseMeasure T g n R j q).toReal-
      (∑q:CutCase T g n R j,∫⁻x,caseNN F T g n R hR j hj hLarge (negativeTest f) q x
        ∂caseMeasure T g n R j q).toReal:=by rw [case_sum_eq_rawSlotIntegral,case_sum_eq_rawSlotIntegral]
    _=∑q:CutCase T g n R j,∫x,
      (caseNN F T g n R hR j hj hLarge (positiveTest f) q x).toReal-
      (caseNN F T g n R hR j hj hLarge (negativeTest f) q x).toReal
        ∂caseMeasure T g n R j q:=hSum.2
    _=_:=Finset.sum_congr rfl (fun q _=>integral_congr_ae
      (Filter.Eventually.of_forall (fun x=>(he q x).symm)))

end WP.V5.SignedCutIntegral
