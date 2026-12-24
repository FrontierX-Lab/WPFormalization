import Papers.WP.Proof.Spectral.Huang.ActualPairCut.Source
import Papers.WP.Proof.Local.GenuineCutFamily.ClassicalConsumer

/-! Actual invariant AH observable is supplied to the EXISTING generic
same-cut WP law. This is an fullAut ordered two-root NN law, retaining all seams and loops.
The actual ambient pair correspondence and slot quotient are separate goals. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.AHPairCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Spectral WP.V5.OrbitalPartition WP.V5.CutOrbital
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

/-- ONE actual intrinsic AH family and ONE genuine actual child-moduli
family precede ALL ordered two-root tests. Full labelled true-cut geometry is retained, with
exact unnormalized WP product and I_D^-1 and physical Jacobian ONCE. -/
theorem exists_actual_pair_cut_orbital_law
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    {g n r:ℕ} (D:MulticurveCutData n r) (W:ℝ) (Mcap:ℕ)
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (hg:WP.Stable g n) (hLabels:SourceLabelsAgree A hcA beta W0 hg)
    (h11:(g,n)≠(1,1)) (h20:(g,n)≠(2,0))
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑c,D.genus c)+r+1=g+D.components) :
    ∃F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ,
    ∃K:∀p:ActualPoint A hcA beta D W,
        PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val,
      (∀c,
        (¬(∃i,i∉zeroSlots D c) →∀f T q,F c f T q=0) ∧
        (∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →Measurable (F c f T)) ∧
        ((∃i,i∉zeroSlots D c) →
          (∀t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c),
            ∃(p:MarkedCarrierPoint W0)(C:PSL2),
              t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
                (markedImage p.representation).val.group) ∧
          ∀(f:ℝ→ℝ)(T:ℝ)
            (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
            (p:MarkedCarrierPoint W0)(C:PSL2),
            t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
              (markedImage p.representation).val.group →
            F c f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T)) ∧
      PointwiseReindexedFamily A hcA beta D W W0 Slices st K ∧
      ∀(f q:ℝ→ℝ)(T S B C:ℝ),HuangTest f T B →HuangTest q S C →
        Measurable (trueShapeSum A hcA beta D W W0 Slices st K
          (fun t=>ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S t))) ∧
        Measurable (fun x:GenuineChildCut.PositiveLengths r=>
          ∫⁻Y:PieceTuple (G:=G) D x.val,
            ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S ⟨x,Y⟩) ∂pieceWP (G:=G) D x.val) ∧
        (∫⁻X,trueShapeSum A hcA beta D W W0 Slices st K
          (fun t=>ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S t)) X
          ∂G.wpMeasure g n (fun _=>0))=
        (D.orientationStabilizerIndex:ℝ≥0∞)⁻¹ *
          ∫⁻x:GenuineChildCut.PositiveLengths r in {x|∀e,x.val e≤W},
            (∫⁻Y:PieceTuple (G:=G) D x.val,
              ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S ⟨x,Y⟩) ∂pieceWP (G:=G) D x.val) *
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  obtain ⟨F,hF,hPsi⟩:=exists_actual_invariant_pair_orbital W0 Slices M N D st
  obtain ⟨K,hK,hLaw⟩:=ReindexedCut.actual_genuine_child_integration A hcA W0 Slices D W beta st hg
    hLabels h11 h20 hConnected hEuler
  refine ⟨F,K,hF,hK,?_⟩
  intro f q T S B C hf hq
  exact hLaw (fun t=>ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S t))
    (hPsi Mcap f q T S B C hf hq).2.1 (hPsi Mcap f q T S B C hf hq).2.2.1

end WP.V5.AHPairCut
