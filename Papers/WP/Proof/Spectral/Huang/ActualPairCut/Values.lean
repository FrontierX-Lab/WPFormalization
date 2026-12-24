import Papers.WP.Proof.Spectral.Huang.ActualPairCut.Product
import Papers.WP.Proof.Spectral.Huang.CutOrbitalIntegration.ActualPiece
import Papers.WP.Proof.Local.TwoRootSlots.Exterior

/-! The cut-moduli scalar is the literal filling-orbital finite sum of the
SAME actual cut component. This consumes normal reindexed geometry, not an
orbital identification field or an arbitrary primitive decoder. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open WP.V5.Stage1

/-- Literal ALL-repetition FF orbital of a genuine original-universe
intrinsic piece. This is not a tuple-fibre family. -/
def pieceOrbital {B:BorderedGeometry.{u,v}} (Q:IntrinsicPiece B) (f:ℝ→ℝ) (T:ℝ):ℝ:=
  ∑alpha∈(Q.model.curves.short T).filter
      (WP.External.ShortFullFillingGeometry.FullFilling Q.model Q.boundary),
    ∑nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
      Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
        Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2)

/-- ONE whole genuine cut identification transports BOTH ordered AH
values and the complete eligibility predicate before their tests. There is
no large-genus or root-uniqueness shortcut, nor a tuple/AH substitution. -/
theorem pair_value_is_actual
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    {g n r:ℕ} (D:MulticurveCutData n r) (W:ℝ)
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (hPoint:∀c,(∃i,i∉zeroSlots D c) →
      ∀t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c),
        ∃(q:MarkedCarrierPoint W0)(C:PSL2),
          t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
            (markedImage q.representation).val.group)
    (hValue:∀c,(∃i,i∉zeroSlots D c) →
      ∀(f:ℝ→ℝ)(T:ℝ)
        (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
        (q:MarkedCarrierPoint W0)(C:PSL2),
        t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
          (markedImage q.representation).val.group →
        F c f T (Quot.mk _ t)=huangFillingOrbital (q.surface Slices M) f T)
    (K:∀p:ActualPoint A hcA beta D W,
      PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
    (hK:PointwiseReindexedFamily A hcA beta D W W0 Slices st K)
    (p:ActualPoint A hcA beta D W) (hConnected:D.ConnectedWithin Finset.univ)
    (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ):
    pairCutOrbitalSum W0 Slices D st F Mcap f q T S
      ⟨actualLengths A hcA beta D W p,K p⟩=
    ∑roots:Fin 2→Fin (actualDescriptor A hcA beta D W p).components,
      if PairCutCover.Eligible (actualDescriptor A hcA beta D W p) Mcap roots then
        pieceOrbital (actualPiece A hcA beta D W p (roots 0)) f T*
          pieceOrbital (actualPiece A hcA beta D W p (roots 1)) q S else 0:=by
  obtain ⟨a,hID⟩:=hK p
  let e:(Fin 2→Fin (actualDescriptor A hcA beta D W p).components)≃
      (Fin 2→Fin D.components):=Equiv.piCongrRight (fun _=>a.vertexEquiv)
  unfold pairCutOrbitalSum
  symm
  apply Fintype.sum_equiv e
  intro roots
  have he:PairCutCover.Eligible (actualDescriptor A hcA beta D W p) Mcap roots ↔
      PairCutCover.Eligible D Mcap (fun i=>a.vertexEquiv (roots i)):=by
    constructor
    · exact DisjointTemplate.pair_eligible_transport a roots
    · intro h
      have hh:=DisjointTemplate.pair_eligible_transport a.symm (fun i=>a.vertexEquiv (roots i)) h
      change PairCutCover.Eligible (actualDescriptor A hcA beta D W p) Mcap
        (fun i=>a.vertexEquiv.symm (a.vertexEquiv (roots i))) at hh
      simpa only [Equiv.symm_apply_apply] using hh
  change (if PairCutCover.Eligible (actualDescriptor A hcA beta D W p) Mcap roots then _ else 0)=
    if PairCutCover.Eligible D Mcap (fun i=>a.vertexEquiv (roots i)) then _ else 0
  by_cases hroot:PairCutCover.Eligible (actualDescriptor A hcA beta D W p) Mcap roots
  · rw [ite_eq_left hroot,ite_eq_left ((he).mp hroot)]
    have hExterior:=PairSlots.connected_pair_roots_have_exterior D hConnected
      (fun i=>a.vertexEquiv (roots i)) ((he.mp hroot).1)
    have hPos (i:Fin 2):∃j,j∉zeroSlots D (a.vertexEquiv (roots i)):=by
      obtain ⟨side,_hOutside⟩:=hExterior i
      exact (positive_slot_iff_halfside D (a.vertexEquiv (roots i))).mpr
        ⟨side.val,side.property⟩
    have h0:=WP.V5.CutOrbitalIntegration.component_value_is_actual_orbital A hcA W0 Slices M N D W beta st F
      hPoint hValue p a (roots 0) (K p (a.vertexEquiv (roots 0))) (hID (roots 0)) (hPos 0) f T
    have h1:=WP.V5.CutOrbitalIntegration.component_value_is_actual_orbital A hcA W0 Slices M N D W beta st F
      hPoint hValue p a (roots 1) (K p (a.vertexEquiv (roots 1))) (hID (roots 1)) (hPos 1) q S
    exact congrArg₂ (fun x y:ℝ=>x*y) h0.symm h1.symm
  · rw [ite_eq_right hroot,ite_eq_right (fun hh=>hroot (he.mpr hh))]

end WP.V5.AHPairCut
