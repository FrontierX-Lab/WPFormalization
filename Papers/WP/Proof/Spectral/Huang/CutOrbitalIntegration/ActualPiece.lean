import Papers.WP.Proof.Spectral.Huang.CutOrbitalIntegration.Law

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
namespace WP.V5.CutOrbitalIntegration
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Spectral WP.V5.OrbitalPartition WP.V5.CutOrbital
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

/-- Actual intrinsic component identity for a represented child point. The
intermediate hPoint/hValue are outputs of exists_cut_component_orbitals.
The actual piece/core/source identification is the existing normal output of
the OWN true-cut family, with the whole isomorphism and every slot retained. -/
theorem component_value_is_actual_orbital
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
    (p:ActualPoint A hcA beta D W)
    (a:MulticurveCutData.Isomorphism (actualDescriptor A hcA beta D W p) D)
    (c:Fin (actualDescriptor A hcA beta D W p).components)
    (Y:G.Moduli (D.genus (a.vertexEquiv c)) (D.boundaryCount (a.vertexEquiv c))
      (D.boundaryLengths (actualLengths A hcA beta D W p).val (a.vertexEquiv c)))
    (hID:ReindexedPieceIdentification A hcA beta D W W0 Slices st p a c Y)
    (hPos:∃i,i∉zeroSlots D (a.vertexEquiv c))
    (f:ℝ→ℝ) (T:ℝ) :
    F (a.vertexEquiv c) f T
      (moduliSlice (pieceReference W0 D st (a.vertexEquiv c))
        (cutLengthFace D (actualLengths A hcA beta D W p) (a.vertexEquiv c))
        (((Slices.typeSource _ _ (st (a.vertexEquiv c))).toOriginal _
          (cutLengthFace D (actualLengths A hcA beta D W p) (a.vertexEquiv c)).nonnegative).symm Y))=
      (∑gamma∈((actualPiece A hcA beta D W p c).model.curves.short T).filter
          (WP.External.ShortFullFillingGeometry.FullFilling (actualPiece A hcA beta D W p c).model
            (actualPiece A hcA beta D W p c).boundary),
        ∑nu∈Finset.Icc 1 ⌊T/(actualPiece A hcA beta D W p c).model.curves.length gamma⌋₊,
          (actualPiece A hcA beta D W p c).model.curves.length gamma*
            f (nu*(actualPiece A hcA beta D W p c).model.curves.length gamma)/
            Real.sinh (nu*(actualPiece A hcA beta D W p c).model.curves.length gamma/2)) := by
  obtain ⟨rho,C0,hY,_hGenus,_hBoundary,_hCusps⟩:=hID
  let tr:TotalRepresentation (pieceReference W0 D st (a.vertexEquiv c))
      (zeroSlots D (a.vertexEquiv c)):=
    ⟨(cutLengthFace D (actualLengths A hcA beta D W p) (a.vertexEquiv c),rho.val),rho.property⟩
  obtain ⟨q,C,hC⟩:=hPoint (a.vertexEquiv c) hPos tr
  have hF:=hValue (a.vertexEquiv c) hPos f T tr q C hC
  have hCore:=literal_core_orbital_value W0 Slices M N
    (actualPiece A hcA beta D W p c).model (actualPiece A hcA beta D W p c).boundary C0 q C hC f T
  rw [←hY,MeasurableEquiv.symm_apply_apply]
  exact hF.trans hCore.symm

end WP.V5.CutOrbitalIntegration
