import Papers.WP.Proof.Local.ActualOrbitalVolumeProduct.Definitions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalVolume
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

/-- True signed integrability and nonnegativity, supplied by the OWN
actual family, identify its NN root integral with physical V times the
SAME actual normalized average. Zero-slot and zero-mass cases are included. -/
theorem root_nn_integral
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
    (hZero:∀c,¬(∃i,i∉zeroSlots D c) →∀f T q,F c f T q=0)
    (c:Fin D.components) (x:PositiveLengths r) (f:ℝ→ℝ) (T B:ℝ)
    (hf:HuangTest f T B) (hNonneg:∀c q,0≤F c f T q) :
    (∫⁻Y:G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c),
      ENNReal.ofReal (F c f T
        (moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)
          (((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Y)))
      ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c))=
    ENNReal.ofReal (wpVolume G (D.genus c) (D.boundaryCount c)
      (D.boundaryLengths x.val c)*rootAverage M D st c x f T) :=by
  let k:=Fintype.card (CarrierSide D c)
  let lab:Fin k≃CarrierSide D c:=(Fintype.equivFin (CarrierSide D c)).symm
  by_cases hk:0<k
  · obtain ⟨e,_hMP,he⟩:=actual_root_wp_integrals W0 Slices M N D st F hValue c k lab hk x
    let mu:=G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
    let value (Y:G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)):=
      F c f T (moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)
        (((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Y))
    have hi:Integrable value mu:=(he f T B hf).2.1
    have hlin:(∫⁻Y,ENNReal.ofReal (value Y) ∂mu)=ENNReal.ofReal (∫Y,value Y ∂mu):=
      (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (fun _Y=>hNonneg c _))).symm
    have hAvg:rootAverage M D st c x f T=
        huangCarrierFibre G M (D.genus c) (cuspCount D c) k
          (carrier_boundaryCount D c lab ▸st c) (fun i=>x.val (edgeOf D c lab i)) f T:=by
      unfold rootAverage
      dsimp only
      split_ifs with hh
      · rfl
      · exact (hh hk).elim
    change (∫⁻Y,ENNReal.ofReal (value Y) ∂mu)=_
    exact hlin.trans (congrArg ENNReal.ofReal ((he f T B hf).2.2.trans
      (congrArg (fun a=>wpVolume G (D.genus c) (D.boundaryCount c)
        (D.boundaryLengths x.val c)*a) hAvg.symm)))
  · have hEmpty:¬∃i,i∉zeroSlots D c:=by
      intro hp
      obtain ⟨q,hq⟩:=(positive_slot_iff_halfside D c).mp hp
      have : Nonempty (CarrierSide D c):=⟨⟨q,hq⟩⟩
      exact hk (Fintype.card_pos_iff.mpr this)
    have hAvg:rootAverage M D st c x f T=0:=by
      unfold rootAverage
      dsimp only
      split_ifs with hh
      · exact (hk hh).elim
      · rfl
    simp only [hZero c hEmpty,ENNReal.ofReal_zero,lintegral_zero,hAvg,mul_zero]


end WP.V5.OrbitalVolume
