import Papers.WP.Proof.Local.ActualStarOrbitalValues.Empty
import Papers.WP.Proof.Spectral.Huang.CutOrbitalIntegration.ActualPiece
import Papers.WP.Proof.Local.ActualOrbitalOrderedNN.Ordered
import Papers.WP.Proof.Local.ActualFillingAreaCap.Single
import Papers.WP.Proof.Combinatorics.CarrierCut.Connectivity

/-! OWN zero-positive-slot/closed-root exclusion for SAME actual components.
No k>=1 intrinsic-fibre input is extended to the empty-boundary branch. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.StarOrbitalValues
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral WP.V5.OrbitalPartition WP.V5.CutOrbital
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.WindowRecords WP.V5.RootedWindows
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.Representation
open WP.V5.StarOrbitalCut WP.V5.CutOrbitalIntegration
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

/-- The actual joint full-star AH scalar equals the SAME literal actual
component sum for every positive cut order. hPoint/hValue are only the
intermediate OWN provider outputs; the public consumer supplies them.
One whole descriptor isomorphism from hK is used before all component tests. -/
theorem positive_star_value_is_actual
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
    (p:ActualPoint A hcA beta D W) (hr:0<r) (f:ℝ→ℝ) (T:ℝ) :
    starCutOrbitalSum W0 Slices D st F f T ⟨actualLengths A hcA beta D W p,K p⟩=
      ∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,
          (actualDescriptor A hcA beta D W p).edgeVertex (e,b)=c),
        (let Q:=actualPiece A hcA beta D W p c
          ∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
            ∑nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
              Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
                Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2)) :=by
  obtain ⟨a,hID⟩:=hK p
  unfold starCutOrbitalSum
  symm
  apply Finset.sum_equiv a.vertexEquiv
  · intro c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact allIncident_transport a c
    · intro hs
      have hback:=allIncident_transport a.symm (a.vertexEquiv c) hs
      simpa only [MulticurveCutData.Isomorphism.symm,Equiv.symm_apply_apply] using hback
  · intro c hc
    have hs:∀e:Fin r,∃b:Fin 2,(actualDescriptor A hcA beta D W p).edgeVertex (e,b)=c:=
      (Finset.mem_filter.mp hc).2
    have hsD:=allIncident_transport a c hs
    obtain ⟨b,hb⟩:=hsD ⟨0,hr⟩
    have hp:∃i,i∉zeroSlots D (a.vertexEquiv c):=
      (positive_slot_iff_halfside D (a.vertexEquiv c)).mpr ⟨(⟨0,hr⟩,b),hb⟩
    exact (component_value_is_actual_orbital A hcA W0 Slices M N D W beta st F hPoint hValue
      p a c (K p (a.vertexEquiv c)) (hID c) hp f T).symm

end WP.V5.StarOrbitalValues
