import Papers.WP.Proof.Spectral.Huang.ActualPairCut.Values

/-! Genuine original ordered two-child AH cut law. All actual windows
and eligible ordered roots are retained; representatives remain proof-local. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHPairCut
open WP.V5.Stage1
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral WP.V5.OrbitalPartition WP.V5.CutOrbital
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.Representation
open WP.V5.StarOrbitalCut WP.V5.CutOrbitalIntegration
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

/-- Literal actual common-cut AH pair sum. Actual ordered windows are
counted once, with their OWN descriptor and ALL eligible ordered roots.
The NN expression clips the whole signed sum; no clip/sum exchange is made. -/
def actualPairShapeSum
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {g n r:ℕ} (D:MulticurveCutData n r) (W:ℝ)
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ) (X:G.Moduli g n (fun _=>0)):ℝ≥0∞:=by
  classical
  exact ∑'sigma:Window (A.model g n X) r W,
    if Nonempty (MulticurveCutData.Isomorphism
      (descriptor (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) sigma) D)
    then ENNReal.ofReal (∑roots:Fin 2→Fin
      (descriptor (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) sigma).components,
      if PairCutCover.Eligible
        (descriptor (A.model g n X) (hcA g n X)
          (chosenSourceLift (A.model g n X).surface) (beta X) sigma) Mcap roots then
        pieceOrbital (piece (A.model g n X) (hcA g n X)
          (chosenSourceLift (A.model g n X).surface) (beta X) sigma (roots 0)) f T*
        pieceOrbital (piece (A.model g n X) (hcA g n X)
          (chosenSourceLift (A.model g n X).surface) (beta X) sigma (roots 1)) q S else 0)
    else 0

/-- SAME original actual common-cut pair sum is genuinely Borel and obeys
full-index WP disintegration. The one whole family and every representative
stay inside the proof. No ambient pair coverage, edge/slot factorial or
second-moment limit is assumed or claimed. Distinct connected roots supply
the positive slots internally, including the zero-order empty pair case. -/
theorem exists_actual_pair_shape_orbital_law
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
      ∀(f q:ℝ→ℝ)(T S B C:ℝ),HuangTest f T B →HuangTest q S C →
        Measurable (actualPairShapeSum A hcA D W beta Mcap f q T S) ∧
        Measurable (fun x:GenuineChildCut.PositiveLengths r=>
          ∫⁻Y:PieceTuple (G:=G) D x.val,
            ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S ⟨x,Y⟩)
              ∂pieceWP (G:=G) D x.val) ∧
        (∫⁻X,actualPairShapeSum A hcA D W beta Mcap f q T S X
          ∂G.wpMeasure g n (fun _=>0))=
        (D.orientationStabilizerIndex:ℝ≥0∞)⁻¹ *
          ∫⁻x:GenuineChildCut.PositiveLengths r in {x|∀e,x.val e≤W},
            (∫⁻Y:PieceTuple (G:=G) D x.val,
              ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S ⟨x,Y⟩)
                ∂pieceWP (G:=G) D x.val)*
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=by
  obtain ⟨F,K,hF,hK,hLaw⟩:=exists_actual_pair_cut_orbital_law
    A hcA W0 Slices M N D W Mcap beta st hg hLabels h11 h20 hConnected hEuler
  refine ⟨F,hF,?_⟩
  intro f q T S B C hf hq
  have hActual:trueShapeSum A hcA beta D W W0 Slices st K
      (fun t=>ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S t))=
      actualPairShapeSum A hcA D W beta Mcap f q T S:=by
    funext X
    unfold trueShapeSum actualPairShapeSum
    apply tsum_congr
    intro sigma
    split_ifs with hi
    · exact congrArg ENNReal.ofReal (pair_value_is_actual A hcA W0 Slices M N D W beta st F
        (fun c hp=>((hF c).2.2 hp).1) (fun c hp=>((hF c).2.2 hp).2)
        K hK ⟨X,sigma,hi⟩ hConnected Mcap f q T S)
    · rfl
  have hOut:=hLaw f q T S B C hf hq
  rw [hActual] at hOut
  exact hOut

end WP.V5.AHPairCut
