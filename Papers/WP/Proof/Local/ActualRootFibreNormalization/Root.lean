import Papers.WP.Proof.Local.ActualRootFibreNormalization.Dimension
import Papers.WP.Proof.Spectral.Huang.CutOrbital.Source

/-! The actual root fibre, with complete supplied physical slot labels,
consumes the real same-source WP normalization. Both equal-length loop
sides remain separate coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.RootFibre
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

/-- ANY complete original root slot labelling fixes the literal physical
source vector. For each positive x there is ONE WP geometric equivalence
before all tests; true signed L1 and the physical V*average identity follow.
The intermediate hValue is an OWN output of the actual source family. -/
theorem actual_root_wp_integrals
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (hValue:∀c,(∃i,i∉zeroSlots D c) →
      ∀(f:ℝ→ℝ)(T:ℝ)
        (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
        (p:MarkedCarrierPoint W0)(C:PSL2),
        t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
          (markedImage p.representation).val.group →
        F c f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T)
    (c:Fin D.components) (k:ℕ) (lab:Fin k≃CarrierSide D c) (hk:1≤k)
    (x:PositiveLengths r) :
    ∃e:G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)≃ᵐ
        G.Moduli (D.genus c) (cuspCount D c+k)
          (carrierBoundaryLengths (cuspCount D c) (fun i=>x.val (edgeOf D c lab i))),
      MeasurePreserving e
        (G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c))
        (G.wpMeasure (D.genus c) (cuspCount D c+k)
          (carrierBoundaryLengths (cuspCount D c) (fun i=>x.val (edgeOf D c lab i)))) ∧
      ∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →
        (∀Y,F c f T (moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)
          (((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Y))=
          huangFillingOrbital (M.realize (D.genus c) (cuspCount D c) k
            (carrier_boundaryCount D c lab ▸ st c) (fun i=>x.val (edgeOf D c lab i))
            (fun i=>x.property (edgeOf D c lab i)) (e Y)) f T) ∧
        Integrable (fun Y=>F c f T
          (moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)
            (((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Y)))
          (G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)) ∧
        (∫Y,F c f T
          (moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)
            (((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Y))
          ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c))=
        wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)*
          huangCarrierFibre G M (D.genus c) (cuspCount D c) k
            (carrier_boundaryCount D c lab ▸ st c) (fun i=>x.val (edgeOf D c lab i)) f T :=by
  let i:Fin k:=⟨0,lt_of_lt_of_le Nat.zero_lt_one hk⟩
  have hp:∃j,j∉zeroSlots D c:=
    (positive_slot_iff_halfside D c).mpr ⟨(lab i).val,(lab i).property⟩
  exact actual_face_wp_integrals_equiv_dimension W0 Slices M N
    (D.genus c) (D.boundaryCount c) (cuspCount D c) k (st c) hk
    (carrier_boundaryCount D c lab) (zeroSlots D c) (fullBoundaryEquiv D c lab)
    (fullBoundary_sort D c lab) (F c) (hValue c hp) (cutLengthFace D x c)
    (fun i=>x.val (edgeOf D c lab i)) (fun i=>x.property (edgeOf D c lab i))
    (fullBoundary_lengths D c lab x.val)

end WP.V5.RootFibre
