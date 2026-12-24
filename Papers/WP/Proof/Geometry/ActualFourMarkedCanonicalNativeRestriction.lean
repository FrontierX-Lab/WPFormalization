import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalFiniteNativeAtlas
import Papers.WP.Proof.Geometry.Node.ActualNativeExtSheafMapCoherence

/-! The original finite canonical atlas restricts through the exact
native chart maps already used for the original hypersurface Ext line. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.MarkedCurves WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole

namespace WP.Geometry.GlobalConormal

open ProjectiveMarkedSmoothing

variable (K : Type) [Field K]

private abbrev F (i : Fin 3) := actualFourMarkedCanonicalFiniteNativeFrames K i

/-- The original canonical and hypersurface frames use the same native
ring, with the dependent chart index understood via this identity. -/
def actualFourMarkedCanonicalNativeRingIso (i : Fin 3) : nativeRing K i ≅ (F K i).ring := by
  refine Fin.cases ?_ ?_ i
  · exact Iso.refl _
  intro j
  refine Fin.cases ?_ ?_ j
  · exact Iso.refl _
  intro k
  refine Fin.cases ?_ ?_ k
  · exact Iso.refl _
  intro l
  exact l.elim0

private theorem canonicalNative_toOriginal (i : Fin 3) :
    (F K i).toOriginal = Spec.map (actualFourMarkedCanonicalNativeRingIso K i).hom ≫
      nativeChart K i := by
  fin_cases i
  · change nativeChart K 0 = Spec.map (𝟙 (nativeRing K 0)) ≫ nativeChart K 0
    rw [Spec.map_id, Category.id_comp]
  · change nativeChart K 1 = Spec.map (𝟙 (nativeRing K 1)) ≫ nativeChart K 1
    rw [Spec.map_id, Category.id_comp]
  · change nativeChart K 2 = Spec.map (𝟙 (nativeRing K 2)) ≫ nativeChart K 2
    rw [Spec.map_id, Category.id_comp]

private theorem nativeRingToOriginalOpen (i : Fin 3) {W : (Family K).Opens}
    (hW : IsAffineOpen W) (hi : W ≤ familyChart K i) :
    Spec.map (CommRingCat.ofHom (chartRingToOpen K i W hi)) ≫ nativeChart K i = hW.fromSpec := by
  apply (cancel_epi hW.isoSpec.hom).mp
  rw [IsAffineOpen.isoSpec_hom, ← Category.assoc, nativeOpenChartMap_factor,
    nativeOpenChartMap_triangle, IsAffineOpen.toSpecΓ_fromSpec]

private theorem canonicalNative_fromAffineOpen (i : Fin 3) {W : (Family K).Opens}
    (hW : IsAffineOpen W) (hi : W ≤ (F K i).originalOpen) :
    let h := hi.trans (actualFourMarkedCanonicalFiniteNativeFrames_open K i).le
    (F K i).fromAffineOpen hW hi = Spec.map ((actualFourMarkedCanonicalNativeRingIso K i).inv ≫
      CommRingCat.ofHom (chartRingToOpen K i W h)) := by
  dsimp only
  apply (cancel_mono (F K i).toOriginal).mp
  rw [ActualRelativeCanonicalModuleFrame.fromAffineOpen_comp, Spec.map_comp,
    canonicalNative_toOriginal, Category.assoc, ← Category.assoc
      (Spec.map (actualFourMarkedCanonicalNativeRingIso K i).inv), ← Spec.map_comp,
    Iso.hom_inv_id, Spec.map_id, Category.id_comp, nativeRingToOriginalOpen]

/-- The canonical and the hypersurface native charts use the same
literal coefficient restriction to any original affine subopen. -/
theorem actualFourMarkedCanonicalNativeRestriction (i : Fin 3) {W : (Family K).Opens}
    (hW : IsAffineOpen W) (hi : W ≤ (F K i).originalOpen)
    (r : nativeRing K i) :
    letI := actualAffineMapAlgebra ((F K i).fromAffineOpen hW hi)
    let h := hi.trans (actualFourMarkedCanonicalFiniteNativeFrames_open K i).le
    algebraMap (F K i).ring Γ(Family K, W) ((actualFourMarkedCanonicalNativeRingIso K i).hom r) =
      chartRingToOpen K i W h r := by
  let := actualAffineMapAlgebra ((F K i).fromAffineOpen hW hi)
  change (Spec.preimage ((F K i).fromAffineOpen hW hi))
    ((actualFourMarkedCanonicalNativeRingIso K i).hom r) = _
  rw [canonicalNative_fromAffineOpen, Spec.preimage_map, ← CommRingCat.comp_apply,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rfl

end WP.Geometry.GlobalConormal
