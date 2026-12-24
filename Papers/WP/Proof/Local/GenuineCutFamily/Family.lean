import Papers.WP.Proof.Local.GenuineCutFamily.Identification

/-! Actual pointwise preimages for the ENTIRE finite cut, transported to a
fixed target descriptor. A single isomorphism is chosen before all components;
the entire family precedes every observable. No Borel-by-choice claim. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.ReindexedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.WPSource WP.V5.Local.CoreMarking WP.V5.CutComponentFamily WP.V5.CutCoreDictionary
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {Theory:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Theory}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (S0:ClassicalBorderedSlices W0)
  {g n r:ℕ} (D0:MulticurveCutData n r) (W:ℝ)
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st:∀c,WP.Stable (D0.genus c) (D0.boundaryCount c))
local instance familyPointDiscrete (X:G.Moduli g n (fun _=>0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group:=
  source_lift_discrete (A.model g n X).surface _
local instance familyPointFree (X:G.Moduli g n (fun _=>0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ:=
  source_lift_free (A.model g n X).surface _

theorem exists_actual_piece_identification (hg:WP.Stable g n)
    (p:ActualPoint A hcA beta D0 W)
    (a:MulticurveCutData.Isomorphism (actualDescriptor A hcA beta D0 W p) D0)
    (c:Fin (actualDescriptor A hcA beta D0 W p).components) :
    ∃Y:G.Moduli (D0.genus (a.vertexEquiv c)) (D0.boundaryCount (a.vertexEquiv c))
        (D0.boundaryLengths (actualLengths A hcA beta D0 W p).val (a.vertexEquiv c)),
      ReindexedPieceIdentification A hcA beta D0 W W0 S0 st p a c Y:=by
  let B:=A.model g n p.1
  let hc:=hcA g n p.1
  let h:=SB.regularity g n hg p.1
  let l:=chosenSourceLift B.surface
  let kappa:=nativeTuple B hc l p.2.val
  let hi:=nativeTuple_injective B hc l p.2.val
  let hs:=nativeTuple_simple B hc l p.2.val
  let hd:=nativeTuple_disjoint B hc l p.2.val
  let x:Fin r→ℝ:=(actualLengths A hcA beta D0 W p).val
  let Src:=W0.typeData (D0.genus (a.vertexEquiv c)) (D0.boundaryCount (a.vertexEquiv c)) (st (a.vertexEquiv c))
  let L:=D0.boundaryLengths x (a.vertexEquiv c)
  have hx:x=sourceEdgeLengths B hc l kappa:=by
    funext i
    change B.curves.length (p.2.val.val i)=B.curves.length
      ((primitiveEquiv B.surface hc B.curves l).symm (primitiveEquiv B.surface hc B.curves l (p.2.val.val i)))
    rw [Equiv.symm_apply_apply]
  obtain ⟨M,rho,C0,C,hRho,hImage,hC0,hC⟩:=exists_reindexed_marked_point_at B hc h l kappa hi hs hd
    (beta p.1) D0 a c Src.reference Src.referencePeripheral Src.pants x hx
  let Y: G.Moduli (D0.genus (a.vertexEquiv c)) (D0.boundaryCount (a.vertexEquiv c)) L:=
    (S0.typeSource _ _ (st (a.vertexEquiv c))).toOriginal L
      (cutLengthFace D0 (actualLengths A hcA beta D0 W p) (a.vertexEquiv c)).nonnegative (toModuli rho)
  refine ⟨Y,rho,C,rfl,?_,?_,?_⟩
  · exact (pieceAt_genus B hc l kappa hi hs hd (beta p.1) c).trans (a.genus_eq c).symm
  · intro j
    have he:=componentSlots_halfside B hc l kappa hi hs hd (beta p.1) D0 a c j
    change componentSlots B hc l kappa hi hs hd (beta p.1) D0 a c
      (Fin.natAdd (actualPiece A hcA beta D0 W p c).model.cusps j)=
        targetBoundaryIndex A hcA beta D0 W p a c (Sum.inr (actualHalfSide A hcA beta D0 W p c j)) at he
    constructor
    · change D0.boundaryLengths x (a.vertexEquiv c) _=_
      rw [hx,←he]
      change D0.boundaryLengths (sourceEdgeLengths B hc l kappa) (a.vertexEquiv c)
        (componentSlots B hc l kappa hi hs hd (beta p.1) D0 a c
          (Fin.natAdd (pieceAt B hc l kappa hi hs hd (beta p.1) c).model.cusps j))=
        (pieceAt B hc l kappa hi hs hd (beta p.1) c).model.curves.length
          ((pieceAt B hc l kappa hi hs hd (beta p.1) c).boundary.curve j)
      calc
        _ = WP.V5.Spectral.carrierBoundaryLengths
          (pieceAt B hc l kappa hi hs hd (beta p.1) c).model.cusps
          (sourceBoundaryPeriods B hc l kappa hi hs hd (beta p.1) c)
          (Fin.natAdd (pieceAt B hc l kappa hi hs hd (beta p.1) c).model.cusps j) :=
            congrFun (componentSlots_lengths B hc l kappa hi hs hd (beta p.1) D0 a c) _
        _ = _ := by
          rw [WP.V5.Spectral.carrierBoundaryLengths,Fin.append_right]
          rfl
    · have hb:=marked_boundary_class B hc h l kappa hi hs hd (beta p.1) D0 a c
        Src.reference Src.referencePeripheral M x rho hRho j
      have htarget:=congrArg (fun i=>SameBoundaryDeckClass (actualPiece A hcA beta D0 W p c).model.surface
        (((actualPiece A hcA beta D0 W p c).model.curves.representative
          ((actualPiece A hcA beta D0 W p c).boundary.curve j)).deck:DeckIsometry)
        (rho.val.hom (Src.referencePeripheral.generator i))) he
      have hb':=htarget.mp hb
      simpa only [hC,one_mul,inv_one,mul_one] using hb'
  · intro j
    let i:Fin (pieceAt B hc l kappa hi hs hd (beta p.1) c).model.cusps:=
      (cuspEquiv B hc l kappa hi hs hd (beta p.1) c).symm j
    have hiLabel:cuspEquiv B hc l kappa hi hs hd (beta p.1) c i=j:=Equiv.apply_symm_apply _ j
    have he:=componentSlots_cusp B hc l kappa hi hs hd (beta p.1) D0 a c i
    change componentSlots B hc l kappa hi hs hd (beta p.1) D0 a c
      (Fin.castAdd (actualPiece A hcA beta D0 W p c).model.boundaries i)=
        targetBoundaryIndex A hcA beta D0 W p a c
          (Sum.inl (cuspEquiv B hc l kappa hi hs hd (beta p.1) c i)) at he
    rw [hiLabel] at he
    have hb:=marked_cusp_class B hc h l kappa hi hs hd (beta p.1) D0 a c
      Src.reference Src.referencePeripheral M x rho hRho i
    change componentSlots B hc l kappa hi hs hd (beta p.1) D0 a c
      (Fin.castAdd (pieceAt B hc l kappa hi hs hd (beta p.1) c).model.boundaries i)=
      targetBoundaryIndex A hcA beta D0 W p a c (Sum.inl j) at he
    simp only [hC,one_mul,inv_one,mul_one]
    change SameBoundaryDeckClass B.surface
      (pslToIsometryHom (rho.val.hom (Src.referencePeripheral.generator
        (targetBoundaryIndex A hcA beta D0 W p a c (Sum.inl j)))))
      (l.equivalence (cuspClassPrimitive l.group (beta p.1 j.val)).val:PSL2)
    simpa only [he,hiLabel] using hb

/-- ONE whole descriptor isomorphism per actual cut, and ONE complete
component family, before ALL invariant NN observables. This is a genuine
OWN construction of the old target's pointwise precondition, not a new
assumption/field on a cutting law. -/
theorem exists_actual_pointwise_family (hg:WP.Stable g n) :
    ∃F:∀p:ActualPoint A hcA beta D0 W,PieceTuple (G:=G) D0 (actualLengths A hcA beta D0 W p).val,
      PointwiseReindexedFamily A hcA beta D0 W W0 S0 st F:=by
  have hp:∀p:ActualPoint A hcA beta D0 W,
      ∃F:PieceTuple (G:=G) D0 (actualLengths A hcA beta D0 W p).val,
        ∃a:MulticurveCutData.Isomorphism (actualDescriptor A hcA beta D0 W p) D0,
          ∀c,ReindexedPieceIdentification A hcA beta D0 W W0 S0 st p a c (F (a.vertexEquiv c)):=by
    intro p
    let a:MulticurveCutData.Isomorphism (actualDescriptor A hcA beta D0 W p) D0:=Classical.choice p.2.property
    choose Y hY using exists_actual_piece_identification A hcA W0 S0 D0 W beta st hg p a
    let targetType:=fun v:Fin D0.components=>G.Moduli (D0.genus v) (D0.boundaryCount v)
      (D0.boundaryLengths (actualLengths A hcA beta D0 W p).val v)
    let F:PieceTuple (G:=G) D0 (actualLengths A hcA beta D0 W p).val:=
      Equiv.piCongrLeft targetType a.vertexEquiv Y
    refine ⟨F,a,?_⟩
    intro c
    simpa only [F,Equiv.piCongrLeft_apply_apply] using hY c
  choose F hF using hp
  exact ⟨F,hF⟩
end WP.V5.ReindexedCut
