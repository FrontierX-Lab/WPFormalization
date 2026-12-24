import Papers.WP.Proof.Local.TwoCarrierTypedChild.WindowValues

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PairTypedChild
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
  (F : ∀p : ActualPoint A hcA beta D W,
    PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)

open WP.V5.Stage1.PairShape

/-- Original actual Window contribution at fixed ordered root types.
A descriptor isoclass is tested once, never counted by its isomorphisms. -/
def classifiedTypedWindowPairSum (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞)
    (X:G.Moduli g n (fun _=>0)):ℝ≥0∞:=
  ∑'sigma:Window (A.model g n X) r W,
    if Nonempty ((descriptor (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface) (beta X) sigma).Isomorphism D) then
      typedWindowPairSum (A.model g n X) (hcA g n X) (SB.regularity g n hstable X)
        (chosenSourceLift (A.model g n X).surface) (beta X) M k1 k2 typeGenus typeCusps R S j k f q ⟨r,sigma⟩ else 0

/-- The same normally identified child family agrees with the ORIGINAL
actual typed Window sum, not only with a formally defined invariant observable. -/
theorem true_typed_shape_eq_original_class
    (hF:PointwiseReindexedFamily A hcA beta D W W0 S0 st F)
    (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)(R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)(X:G.Moduli g n (fun _=>0)):
    trueShapeSum A hcA beta D W W0 S0 st F
      (typedPairObservable W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq) X=
    classifiedTypedWindowPairSum (SB:=SB) A hcA D W beta hstable M k1 k2 typeGenus typeCusps R S j k f q X:=by
  unfold trueShapeSum classifiedTypedWindowPairSum
  apply tsum_congr
  intro sigma
  split_ifs with hSigma
  · exact typed_observable_eq_original_window A hcA W0 S0 D W beta st hstable F
      ⟨X,sigma,hSigma⟩ hF M k1 k2 typeGenus typeCusps R S j k f hf q hq
  · rfl

/-- TRUE original fixed-type descriptor Window WP disintegration.
The actual common family and its full pointwise identity are supplied
internally, retaining the orientation stabilizer and ONE twist Jacobian. -/
theorem actual_typed_descriptor_window_disintegration
    (hLabels:SourceLabelsAgree A hcA beta W0 hstable)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑c,D.genus c)+r+1=g+D.components):
    ∀(M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)(R S:ℝ)(j k:ℕ)
      (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
      (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q),
      Measurable (classifiedTypedWindowPairSum (SB:=SB) A hcA D W beta hstable M k1 k2 typeGenus typeCusps R S j k f q) ∧
      Measurable (fun x:PositiveLengths r=>∫⁻Y:PieceTuple (G:=G) D x.val,
        typedPairObservable W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq ⟨x,Y⟩
          ∂pieceWP (G:=G) D x.val) ∧
      (∫⁻X,classifiedTypedWindowPairSum (SB:=SB) A hcA D W beta hstable M k1 k2 typeGenus typeCusps R S j k f q X
          ∂G.wpMeasure g n (fun _=>0))=
        (D.orientationStabilizerIndex:ℝ≥0∞)⁻¹*
          ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤W},
            (∫⁻Y:PieceTuple (G:=G) D x.val,
              typedPairObservable W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq ⟨x,Y⟩
                ∂pieceWP (G:=G) D x.val)*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=by
  obtain ⟨F,hF,hLaw⟩:=actual_fixed_types_child_disintegration A hcA W0 S0 D W beta st hstable
    hLabels h11 h20 hConnected hEuler
  intro M k1 k2 typeGenus typeCusps R S j k f hf q hq
  have he:trueShapeSum A hcA beta D W W0 S0 st F
      (typedPairObservable W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq)=
      classifiedTypedWindowPairSum (SB:=SB) A hcA D W beta hstable M k1 k2 typeGenus typeCusps R S j k f q:=by
    funext X
    exact true_typed_shape_eq_original_class A hcA W0 S0 D W beta st hstable F hF
      M k1 k2 typeGenus typeCusps R S j k f hf q hq X
  have hh:=hLaw M k1 k2 typeGenus typeCusps R S j k f hf q hq
  rw [he] at hh
  exact hh

end WP.V5.Stage1.PairTypedChild
