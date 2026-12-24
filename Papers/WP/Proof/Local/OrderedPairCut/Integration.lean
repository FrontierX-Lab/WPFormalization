import Papers.WP.Proof.Local.OrderedPairCut.Observable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.OrderedPairCut
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- The TRUE generic actual child-cut law applied to ALL ordered eligible
root pairs. ONE actual normally identified family precedes every cap,
window, order and pair of NN tests. The original orientation stabilizer and
ONE physical twist Jacobian are retained. This fixed-descriptor identity
is not yet the global original physical-pair enumeration or its slot factors. -/
theorem actual_ordered_pair_observable_disintegration (hg : WP.Stable g n)
    (hLabels : SourceLabelsAgree A hcA beta W0 hg)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑c,D.genus c)+r+1=g+D.components) :
    ∃F : ∀p : ActualPoint A hcA beta D W,
        PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val,
      PointwiseReindexedFamily A hcA beta D W W0 S0 st F ∧
      ∀(M : ℕ) (R S : ℝ) (j k : ℕ)
        (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
        (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q),
        Measurable (trueShapeSum A hcA beta D W W0 S0 st F
          (pairObservable W0 S0 D st M R S j k f hf q hq)) ∧
        Measurable (fun x : PositiveLengths r=>
          ∫⁻Y : PieceTuple (G:=G) D x.val,
            pairObservable W0 S0 D st M R S j k f hf q hq ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) ∧
        (∫⁻X,trueShapeSum A hcA beta D W W0 S0 st F
            (pairObservable W0 S0 D st M R S j k f hf q hq) X ∂G.wpMeasure g n (fun _=>0))=
          (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹*
            ∫⁻x : PositiveLengths r in {x|∀e,x.val e≤W},
              (∫⁻Y : PieceTuple (G:=G) D x.val,
                pairObservable W0 S0 D st M R S j k f hf q hq ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val)*
                ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=by
  obtain ⟨F,hF,hLaw⟩:=WP.V5.ReindexedCut.actual_genuine_child_integration
    A hcA W0 S0 D W beta st hg hLabels h11 h20 hConnected hEuler
  refine ⟨F,hF,?_⟩
  intro M R S j k f hf q hq
  exact hLaw _ (measurable_pairObservable W0 S0 D st M R S j k f hf q hq)
    (pairObservable_invariant W0 S0 D st M R S j k f hf q hq)

end WP.V5.Stage1.OrderedPairCut
