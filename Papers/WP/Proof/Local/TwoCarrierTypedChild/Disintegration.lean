import Papers.WP.Proof.Local.TwoCarrierTypedChild.Invariance

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedChild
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

/-- The original genuine child-cut WP law for FIXED ordered physical
carrier types. ONE same-geometry child family is produced before ALL
types, caps, windows and tests; its full actual identity is retained.
The original orientation stabilizer and ONE twist Jacobian remain. -/
theorem actual_fixed_types_child_disintegration (hg : WP.Stable g n)
    (hLabels : SourceLabelsAgree A hcA beta W0 hg)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑c,D.genus c)+r+1=g+D.components) :
    ∃F : ∀p : ActualPoint A hcA beta D W,
        PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val,
      PointwiseReindexedFamily A hcA beta D W W0 S0 st F ∧
      ∀(M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ) (R S : ℝ) (j k : ℕ)
        (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
        (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q),
        Measurable (trueShapeSum A hcA beta D W W0 S0 st F
          (typedPairObservable W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq)) ∧
        Measurable (fun x : PositiveLengths r=>
          ∫⁻Y : PieceTuple (G:=G) D x.val,
            typedPairObservable W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) ∧
        (∫⁻X,trueShapeSum A hcA beta D W W0 S0 st F
            (typedPairObservable W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq) X ∂G.wpMeasure g n (fun _=>0))=
          (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹*
            ∫⁻x : PositiveLengths r in {x|∀e,x.val e≤W},
              (∫⁻Y : PieceTuple (G:=G) D x.val,
                typedPairObservable W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val)*
                ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=by
  obtain ⟨F,hF,hLaw⟩:=WP.V5.ReindexedCut.actual_genuine_child_integration
    A hcA W0 S0 D W beta st hg hLabels h11 h20 hConnected hEuler
  refine ⟨F,hF,?_⟩
  intro M k1 k2 typeGenus typeCusps R S j k f hf q hq
  exact hLaw _ (measurable_typedPairObservable W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq)
    (typedPairObservable_invariant W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq)

end WP.V5.Stage1.PairTypedChild
