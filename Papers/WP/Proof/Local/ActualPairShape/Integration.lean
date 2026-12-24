import Papers.WP.Proof.Local.ActualPairShape.ShapeSum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PairShape
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (hstable : WP.Stable g n)


/-- The full normally identified two-child generic cut law applied to
ORIGINAL actual Window weights. The family and its ONE common isomorphism
are supplied internally, before ALL caps/radii/orders/tests. No artificial
source identification, measurable decoding or WP conclusion field is assumed. -/
theorem actual_descriptor_pair_window_disintegration
    (hLabels : SourceLabelsAgree A hcA beta W0 hstable)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑c,D.genus c)+r+1=g+D.components) :
    ∀(M : ℕ) (R S : ℝ) (j k : ℕ)
      (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
      (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q),
      Measurable (classifiedWindowPairSum (SB:=SB) A hcA D W beta hstable M R S j k f q) ∧
      Measurable (fun x : PositiveLengths r=>∫⁻Y : PieceTuple (G:=G) D x.val,
        OrderedPairCut.pairObservable W0 S0 D st M R S j k f hf q hq ⟨x,Y⟩
          ∂pieceWP (G:=G) D x.val) ∧
      (∫⁻X,classifiedWindowPairSum (SB:=SB) A hcA D W beta hstable M R S j k f q X
          ∂G.wpMeasure g n (fun _=>0))=
        (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹*
          ∫⁻x : PositiveLengths r in {x|∀e,x.val e≤W},
            (∫⁻Y : PieceTuple (G:=G) D x.val,
              OrderedPairCut.pairObservable W0 S0 D st M R S j k f hf q hq ⟨x,Y⟩
                ∂pieceWP (G:=G) D x.val)*
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=by
  obtain ⟨F,hF,hLaw⟩:=OrderedPairCut.actual_ordered_pair_observable_disintegration
    A hcA W0 S0 D W beta st hstable hLabels h11 h20 hConnected hEuler
  intro M R S j k f hf q hq
  have he : trueShapeSum A hcA beta D W W0 S0 st F
      (OrderedPairCut.pairObservable W0 S0 D st M R S j k f hf q hq)=
      classifiedWindowPairSum (SB:=SB) A hcA D W beta hstable M R S j k f q:=by
    funext X
    exact true_shape_pair_eq_original_window_class A hcA W0 S0 D W beta st hstable F
      hF M R S j k f hf q hq X
  have hh:=hLaw M R S j k f hf q hq
  rw [he] at hh
  exact hh

end WP.V5.Stage1.PairShape
