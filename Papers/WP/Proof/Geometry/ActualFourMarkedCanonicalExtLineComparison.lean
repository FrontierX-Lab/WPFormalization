import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalNativeTransitions
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist
import Batteries.Tactic.OpenPrivate

/-! The actual canonical module on each original conic, read in its
genuine oriented native frames, is the original Ext line. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole WP.Geometry.OriginalExtAmbientTwist
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.Geometry.GlobalConormal

open ProjectiveMarkedSmoothing

open private transition_diag transition_cocycle
  from Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAtlasChoice

variable (K : Type) [Field K]

private abbrev F (i : Fin 3) := actualFourMarkedCanonicalFiniteNativeFrames K i
private abbrev O := familyChart K

private abbrev ratio (i j : Fin 3) : Γ(Family K, O K i ⊓ O K j) :=
  ((familyOverlapUnit K i j)⁻¹).val

private theorem ratio_restrict (i j : Fin 3) {V : (Family K).Opens}
    (h : V ≤ O K i ⊓ O K j) :
    (Family K).presheaf.map (homOfLE h).op (ratio K i j) =
      familyRatioOn K V j i (h.trans inf_le_right) := by
  rw [ratio, ← nativeFrameCoefficient_overlap_inverse K i j]
  exact nativeRatio_restrict K h j i inf_le_right

private theorem ratio_diag (i : Fin 3) :
    (Family K).presheaf.map (homOfLE (le_inf le_rfl le_rfl)).op (ratio K i i) = 1 := by
  rw [ratio_restrict, nativeRatio_self]

private theorem ratio_cocycle (i j k : Fin 3) :
    let V := O K i ⊓ (O K j ⊓ O K k)
    (Family K).presheaf.map (homOfLE (show V ≤ O K i ⊓ O K j from
      le_inf inf_le_left (inf_le_right.trans inf_le_left))).op (ratio K i j) *
      (Family K).presheaf.map (homOfLE (show V ≤ O K j ⊓ O K k from inf_le_right)).op
        (ratio K j k) =
      (Family K).presheaf.map (homOfLE (show V ≤ O K i ⊓ O K k from
        le_inf inf_le_left (inf_le_right.trans inf_le_right))).op (ratio K i k) := by
  intro V
  rw [ratio_restrict, ratio_restrict, ratio_restrict, mul_comm, familyRatioOn_cocycle]

private abbrev line := actualZariskiGluedLine (O K) (ratio K)

private def ratioFrame (i : Fin 3) : (line K).over (O K i) ≅
    (SheafOfModules.unit (Family K).ringCatSheaf).over (O K i) :=
  actualZariskiGluedLine_overFrame (O K) (ratio K) (ratio_diag K) (ratio_cocycle K) i

private theorem ratioFrame_change (i j : Fin 3) :
    (restrictedFrame (Family K) (line K) (ratioFrame K j) (familyOverlap_le_right K i j)).hom =
      (familyOverlapUnit K i j).val •
        (restrictedFrame (Family K) (line K) (ratioFrame K i)
          (familyOverlap_le_left K i j)).hom := by
  ext V t
  let h : V.unop.left ≤ familyOverlap K i j := leOfHom V.unop.hom
  let hi := h.trans (familyOverlap_le_left K i j)
  let hj := h.trans (familyOverlap_le_right K i j)
  have e := actualZariskiGluedLine_overFrame_transition (O K) (ratio K) (ratio_diag K)
    (ratio_cocycle K) hj hi t
  rw [ratio_restrict] at e
  have hu := nativeRatio_overlap K i j V.unop.left h
  let res := (Family K).presheaf.map (homOfLE h).op
  change _ = res (familyOverlapUnit K i j).val * _
  rw [show res (familyOverlapUnit K i j).val = familyRatioOn K V.unop.left i j hi from hu]
  exact e

private def ratioLocalIso (i : Fin 3) : (line K).over (O K i) ≅
    (extMatchingKernel K).over (O K i) := ratioFrame K i ≪≫ (nativeKernelOverFrame K i).symm

private theorem ratioLocalIso_compatible (i j : Fin 3) :
    restrict (Family K) (line K) (extMatchingKernel K) (familyOverlap_le_left K i j)
      (ratioLocalIso K i).hom =
    restrict (Family K) (line K) (extMatchingKernel K) (familyOverlap_le_right K i j)
      (ratioLocalIso K j).hom := by
  let C := Family K
  let T := SheafOfModules.unit C.ringCatSheaf
  let V := familyOverlap K i j
  let hi := familyOverlap_le_left K i j
  let hj := familyOverlap_le_right K i j
  calc
    _ = (restrictedFrame C (line K) (ratioFrame K i) hi).hom ≫
        (restrictedFrame C (extMatchingKernel K) (nativeKernelOverFrame K i) hi).inv :=
      restrict_compose C (line K) T hi _ _
    _ = (restrictedFrame C (line K) (ratioFrame K j) hj).hom ≫
        (restrictedFrame C (extMatchingKernel K) (nativeKernelOverFrame K j) hj).inv :=
      (equal_frame_composites C (line K) (extMatchingKernel K) V
        (restrictedFrame C (line K) (ratioFrame K i) hi)
        (restrictedFrame C (line K) (ratioFrame K j) hj)
        (restrictedFrame C (extMatchingKernel K) (nativeKernelOverFrame K i) hi)
        (restrictedFrame C (extMatchingKernel K) (nativeKernelOverFrame K j) hj)
        (familyOverlapUnit K i j).val (ratioFrame_change K i j)
        (nativeKernelFrame_hom_change K i j)).symm
    _ = _ := (restrict_compose C (line K) T hj _ _).symm

private def ratioExtIso : line K ≅ extMatchingKernel K :=
  Classical.choose (exists_globalIso (Family K) (line K) (extMatchingKernel K)
    (O K) (familyCharts_cover K) (ratioLocalIso K) (ratioLocalIso_compatible K))

private theorem ratioExtIso_frame (i : Fin 3) :
    (ratioExtIso K).hom.over (O K i) ≫ (nativeKernelOverFrame K i).hom =
      (ratioFrame K i).hom := by
  have h := (Classical.choose_spec (exists_globalIso (Family K) (line K) (extMatchingKernel K)
    (O K) (familyCharts_cover K) (ratioLocalIso K) (ratioLocalIso_compatible K))) i
  change (ratioExtIso K).hom.over (O K i) = (ratioLocalIso K i).hom at h
  rw [h]
  simp only [ratioLocalIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

variable [(Family K).IsSeparated]

private theorem canonicalNativeTransition_eq_ratio (i j : Fin 3) :
    (Family K).presheaf.map (homOfLE (inf_le_inf
      (actualFourMarkedCanonicalFiniteNativeFrames_open K i).ge
      (actualFourMarkedCanonicalFiniteNativeFrames_open K j).ge)).op
      (actualCanonicalModuleIndexedTransition (F K) i j) = ratio K i j := by
  let V := O K i ⊓ O K j
  let h := inf_le_inf (actualFourMarkedCanonicalFiniteNativeFrames_open K i).ge
    (actualFourMarkedCanonicalFiniteNativeFrames_open K j).ge
  have hA : IsAffineOpen ((F K i).originalOpen ⊓ (F K j).originalOpen) :=
    (F K i).originalOpen_isAffine.inf (F K j).originalOpen_isAffine
  have hV : IsAffineOpen V := (familyAffineChart K i).2.inf (familyAffineChart K j).2
  change (Family K).presheaf.map (homOfLE h).op
    (((F K j).transition (F K i) hA inf_le_right inf_le_left).val) = ratio K i j
  rw [ActualRelativeCanonicalModuleFrame.transition_restrict]
  exact (actualFourMarkedCanonicalNativeTransition K hV j i inf_le_right inf_le_left).trans
    (nativeFrameCoefficient_overlap_inverse K i j)

private def canonicalNativeToRatioIso : actualCanonicalModuleIndexedLine (F K) ≅ line K :=
  actualZariskiGluedLine_congr _ _ (ratio K) (actualFourMarkedCanonicalFiniteNativeFrames_open K)
    (canonicalNativeTransition_eq_ratio K)

/-- The canonical module from the original affine frames is the very
same native Ext line formed from the original relative conic. -/
def actualFourMarkedCanonicalExtLineIso :
    actualCanonicalModuleAtlasLine (actualFourMarkedCanonicalNativeFrames K) ≅
      extMatchingKernel K :=
  actualFourMarkedCanonicalFiniteNativeAtlasIso K ≪≫
    canonicalNativeToRatioIso K ≪≫ ratioExtIso K

/-- The actual canonical-to-Ext comparison preserves the finite-native
coefficient in the true Ext frame on each original conic chart. -/
theorem actualFourMarkedCanonicalExtLineIso_frame (i : Fin 3)
    (a : Γ(actualCanonicalModuleAtlasLine (actualFourMarkedCanonicalNativeFrames K), O K i)) :
    (nativeKernelOverFrame K i).hom.val.app (op (Over.mk (𝟙 (O K i))))
        ((actualFourMarkedCanonicalExtLineIso K).hom.app (O K i) a) =
      actualCanonicalModuleIndexedLine_sectionFrame (F K) (i := i)
        (actualFourMarkedCanonicalFiniteNativeFrames_open K i).ge
        ((actualFourMarkedCanonicalFiniteNativeAtlasIso K).hom.app (O K i) a) := by
  let v := (actualFourMarkedCanonicalFiniteNativeAtlasIso K).hom.app (O K i) a
  let b := (canonicalNativeToRatioIso K).hom.app (O K i) v
  have h := congrArg (fun g : (line K).over (O K i) ⟶
      (SheafOfModules.unit (Family K).ringCatSheaf).over (O K i) =>
    g.val.app (op (Over.mk (𝟙 (O K i)))) b) (ratioExtIso_frame K i)
  change (nativeKernelOverFrame K i).hom.val.app (op (Over.mk (𝟙 (O K i))))
      ((ratioExtIso K).hom.app (O K i) b) =
    actualZariskiGluedLine_sectionFrame (O K) (ratio K) (ratio_diag K) (ratio_cocycle K)
      (i := i) le_rfl b at h
  change (nativeKernelOverFrame K i).hom.val.app (op (Over.mk (𝟙 (O K i))))
      ((ratioExtIso K).hom.app (O K i) b) = _
  refine h.trans ?_
  exact actualZariskiGluedLine_congr_sectionFrame _ _ (transition_diag (F K))
    (transition_cocycle (F K)) (ratio K) (actualFourMarkedCanonicalFiniteNativeFrames_open K)
    (canonicalNativeTransition_eq_ratio K) (ratio_diag K) (ratio_cocycle K)
    (actualFourMarkedCanonicalFiniteNativeFrames_open K i).ge v

end WP.Geometry.GlobalConormal
