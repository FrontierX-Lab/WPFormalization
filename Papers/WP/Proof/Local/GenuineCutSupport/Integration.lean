import Papers.WP.Proof.Local.GenuineCutSupport.Borel
import Papers.WP.Proof.Local.GenuineCutSupport.Invariance

/-! The full genuine actual cut law instantiated with the proved actual
carrier-fibre observable, without arbitrary-root invariance assumptions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.CutSupport
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {SB : SourceBundle A hcA}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- ONE actual full family precedes all M,R,j and Borel NN tuple tests.
Every admissible root is summed, and the original full stabilizer factor,
physical Jacobian and unnormalized child WP product are retained. This is
a fixed-descriptor component of W7, not its global carrier bijection/sum. -/
theorem actual_carrier_observable_disintegration (hg:WP.Stable g n)
    (hLabels:SourceLabelsAgree A hcA beta W0 hg)
    (h11:(g,n)≠(1,1)) (h20:(g,n)≠(2,0))
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑c,D.genus c)+r+1=g+D.components) :
    ∃F:∀p:ActualPoint A hcA beta D W,
        PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val,
      PointwiseReindexedFamily A hcA beta D W W0 S st F ∧
      ∀(M:ℕ)(R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f),
        Measurable (trueShapeSum A hcA beta D W W0 S st F
          (carrierObservable W0 S D st M R j f hf)) ∧
        Measurable (fun x:PositiveLengths r=>
          ∫⁻Y:PieceTuple (G:=G) D x.val,
            carrierObservable W0 S D st M R j f hf ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) ∧
        (∫⁻X,trueShapeSum A hcA beta D W W0 S st F
            (carrierObservable W0 S D st M R j f hf) X ∂G.wpMeasure g n (fun _=>0)) =
          (D.orientationStabilizerIndex:ℝ≥0∞)⁻¹ *
            ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤W},
              (∫⁻Y:PieceTuple (G:=G) D x.val,
                carrierObservable W0 S D st M R j f hf ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) *
                ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  obtain ⟨F,hF,hLaw⟩:=ReindexedCut.actual_genuine_child_integration
    A hcA W0 S D W beta st hg hLabels h11 h20 hConnected hEuler
  refine ⟨F,hF,?_⟩
  intro M R j f hf
  exact hLaw _ (measurable_carrierObservable W0 S D st M R j f hf)
    (carrierObservable_invariant W0 S D st M R j f hf)

end WP.V5.CutSupport
