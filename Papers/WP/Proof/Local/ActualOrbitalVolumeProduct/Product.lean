import Papers.WP.Proof.Local.ActualOrbitalVolumeProduct.Root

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

/-- The root's physical WP mass and EVERY complementary physical WP mass
combine to the COMPLETE original volume product exactly once. No positive
mass, normalized-probability or source-integral identity is assumed. -/
theorem root_mass_product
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
      ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c))*
      ∏d∈Finset.univ.erase c,G.wpMeasure (D.genus d) (D.boundaryCount d)
        (D.boundaryLengths x.val d) univ=
    ENNReal.ofReal (D.volumeProduct G x.val*rootAverage M D st c x f T) :=by
  rw [root_nn_integral W0 Slices M N D st F hValue hZero c x f T B hf hNonneg]
  let V (d:Fin D.components):=wpVolume G (D.genus d) (D.boundaryCount d)
    (D.boundaryLengths x.val d)
  have hV (d:Fin D.components):0≤V d:=ENNReal.toReal_nonneg
  have hMass (d:Fin D.components):
      G.wpMeasure (D.genus d) (D.boundaryCount d) (D.boundaryLengths x.val d) univ=
        ENNReal.ofReal (V d):=
    (ENNReal.ofReal_toReal
      (G.finite_volume _ _ _ (st d) (cutLengthFace D x d).nonnegative)).symm
  simp_rw [hMass]
  change ENNReal.ofReal (V c*rootAverage M D st c x f T)*
    ∏d∈Finset.univ.erase c,ENNReal.ofReal (V d)=_
  rw [←ENNReal.ofReal_prod_of_nonneg (fun d _=>hV d),
    ←ENNReal.ofReal_mul' (Finset.prod_nonneg (fun d _=>hV d))]
  apply congrArg ENNReal.ofReal
  calc
    (V c*rootAverage M D st c x f T)*(∏d∈Finset.univ.erase c,V d)=
      (V c*∏d∈Finset.univ.erase c,V d)*rootAverage M D st c x f T:=by ring
    _ = D.volumeProduct G x.val*rootAverage M D st c x f T:=by
      rw [Finset.mul_prod_erase Finset.univ V (Finset.mem_univ c)]
      rfl

end WP.V5.OrbitalVolume
