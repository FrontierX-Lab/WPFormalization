import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies
import Papers.WP.Proof.Geometry.Node.NodeBaseChangeScheme
import Papers.WP.Proof.Geometry.Node.GeneralFieldZChart
import Papers.WP.Proof.Geometry.ActualPointedPrestableConicBaseChange
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! The literal split affine node is the Cartesian pullback of the same
node under an arbitrary actual field map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable WP.Geometry.GeneralFieldFibre

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K L : Type) [Field K] [Field L] (f : K →+* L)

/-- Interpret the original smoothing parameter as zero in the new field. -/
private def zeroPoint : Polynomial K →+* L := f.comp (NodeAlgebra.atOrigin K).toRingHom

private theorem zeroPoint_eq_zero : scalarValue K L (zeroPoint K L f) = 0 := by
  change f (NodeAlgebra.atOrigin K X) = 0
  simp [NodeAlgebra.atOrigin]

private theorem fieldPoint_zeroPoint :
    fieldPoint K L (zeroPoint K L f) = Spec.map (CommRingCat.ofHom f) ≫
      NodeBaseChange.originMorphism K := by
  simp only [fieldPoint, zeroPoint, NodeBaseChange.originMorphism, ← Spec.map_comp]
  rfl

private def affineZeroIso : AffineFibre K L (zeroPoint K L f) ≅ NodeModel L :=
  affineFibreQuotientIso K L (zeroPoint K L f) ≪≫
    Scheme.Spec.mapIso (zeroNodeEquiv K L (zeroPoint K L f)
      (zeroPoint_eq_zero K L f)).symm.toRingEquiv.toCommRingCatIso.op

private theorem affineZeroIso_inv_ground :
    (affineZeroIso K L f).inv ≫
      pullback.snd (NodeSmoothing.smoothingMorphism K) (fieldPoint K L (zeroPoint K L f)) =
        nodeGround L := by
  rw [affineZeroIso, Iso.trans_inv, Category.assoc, affineFibreQuotientIso_inv_snd]
  change Spec.map (CommRingCat.ofHom
    (zeroNodeEquiv K L (zeroPoint K L f) (zeroPoint_eq_zero K L f)).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1

private def iteratedNodeIso :
    pullback (pullback.snd (NodeSmoothing.smoothingMorphism K) (NodeBaseChange.originMorphism K))
      (Spec.map (CommRingCat.ofHom f)) ≅ NodeModel L :=
  iteratedPullbackIso (NodeSmoothing.smoothingMorphism K) (NodeBaseChange.originMorphism K)
    (Spec.map (CommRingCat.ofHom f)) ≪≫
    pullback.congrHom rfl (fieldPoint_zeroPoint K L f).symm ≪≫ affineZeroIso K L f

private theorem pullbackCongrHom_inv_snd {X Y S : Scheme.{0}} (p : X ⟶ S)
    {u v : Y ⟶ S} (h : u = v) :
    (pullback.congrHom (show p = p from rfl) h).inv ≫ pullback.snd p u = pullback.snd p v := by
  subst v
  simp [pullback.congrHom]

private theorem iteratedNodeIso_inv_ground :
    (iteratedNodeIso K L f).inv ≫ pullback.snd
      (pullback.snd (NodeSmoothing.smoothingMorphism K) (NodeBaseChange.originMorphism K))
      (Spec.map (CommRingCat.ofHom f)) = nodeGround L := by
  simp only [iteratedNodeIso, Iso.trans_inv, Category.assoc, ← iteratedPullbackIso_snd,
    Iso.inv_hom_id_assoc]
  rw [pullbackCongrHom_inv_snd]
  exact affineZeroIso_inv_ground K L f

/-- The actual node over the new field maps to the original affine node
by changing coefficients through the given field map. -/
def nodeModelFieldProjection : NodeModel L ⟶ NodeModel K :=
  (iteratedNodeIso K L f).inv ≫ pullback.fst
    (pullback.snd (NodeSmoothing.smoothingMorphism K) (NodeBaseChange.originMorphism K))
    (Spec.map (CommRingCat.ofHom f)) ≫ (NodeBaseChange.schemeZeroFiberNodeIso K).hom

theorem nodeModelFieldProjection_isPullback :
    IsPullback (nodeModelFieldProjection K L f) (nodeGround L)
      (nodeGround K) (Spec.map (CommRingCat.ofHom f)) := by
  let i := iteratedNodeIso K L f
  let j := NodeBaseChange.schemeZeroFiberNodeIso K
  apply (IsPullback.of_hasPullback
    (pullback.snd (NodeSmoothing.smoothingMorphism K) (NodeBaseChange.originMorphism K))
    (Spec.map (CommRingCat.ofHom f))).of_iso i j (Iso.refl _) (Iso.refl _)
  · simp only [nodeModelFieldProjection, i, j, Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, ← iteratedNodeIso_inv_ground K L f,
      ← Category.assoc, i.hom_inv_id, Category.id_comp]
  · have h : j.inv ≫ pullback.snd (NodeSmoothing.smoothingMorphism K)
        (NodeBaseChange.originMorphism K) = nodeGround K :=
      NodeBaseChange.schemeZeroFiberNodeIso_inv_snd K
    rw [Iso.refl_hom, Category.comp_id, ← h, Iso.hom_inv_id_assoc]
  · simp


private theorem pullbackCongrHom_inv_fst {X Y S : Scheme.{0}} (p : X ⟶ S)
    {u v : Y ⟶ S} (h : u = v) :
    (pullback.congrHom (show p = p from rfl) h).inv ≫ pullback.fst p u = pullback.fst p v := by
  subst v
  simp [pullback.congrHom]

private theorem affineZeroIso_inv_plane :
    (affineZeroIso K L f).inv ≫
      pullback.fst (NodeSmoothing.smoothingMorphism K) (fieldPoint K L (zeroPoint K L f)) =
        Spec.map (CommRingCat.ofHom (nodeCoefficientMap K L (zeroPoint K L f))) := by
  rw [affineZeroIso, Iso.trans_inv, Category.assoc, affineFibreQuotientIso_inv_fst]
  change Spec.map (CommRingCat.ofHom
    (zeroNodeEquiv K L (zeroPoint K L f) (zeroPoint_eq_zero K L f)).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  rfl

private theorem nodeModelFieldProjection_plane :
    nodeModelFieldProjection K L f ≫ Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (NodeAlgebra.nodeIdeal K))) =
    Spec.map (CommRingCat.ofHom (nodeCoefficientMap K L (zeroPoint K L f))) := by
  rw [← NodeBaseChange.schemeZeroFiberNodeIso_inv_fst]
  simp only [nodeModelFieldProjection, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [iteratedNodeIso, Iso.trans_inv, Category.assoc, ← iteratedPullbackIso_fst,
    Iso.inv_hom_id_assoc]
  rw [pullbackCongrHom_inv_fst]
  exact affineZeroIso_inv_plane K L f

/-- The actual rational origin section of the original affine split node. -/
def nodeOriginSection : Spec (CommRingCat.of K) ⟶ NodeModel K :=
  Spec.map (CommRingCat.ofHom (NodeAlgebra.nodeResidue K).toRingHom)

theorem nodeOriginSection_ground : nodeOriginSection K ≫ nodeGround K = 𝟙 _ := by
  rw [nodeOriginSection, nodeGround, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact (NodeAlgebra.nodeResidue K).commutes a

theorem nodeOriginSection_closedPoint :
    nodeOriginSection K (IsLocalRing.closedPoint K) = nodeOrigin K := by
  apply PrimeSpectrum.ext
  ext x
  change (NodeAlgebra.nodeResidue K x ∈ (IsLocalRing.closedPoint K).asIdeal) ↔
    x ∈ RingHom.ker (NodeAlgebra.nodeResidue K)
  simp [IsLocalRing.closedPoint, IsLocalRing.maximalIdeal_eq_bot, RingHom.mem_ker]

/-- The actual change of fields on the node preserves its exact origin section. -/
theorem nodeOriginSection_fieldProjection :
    nodeOriginSection L ≫ nodeModelFieldProjection K L f =
      Spec.map (CommRingCat.ofHom f) ≫ nodeOriginSection K := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (NodeAlgebra.nodeIdeal K)))
  let r := CommRingCat.ofHom (Ideal.Quotient.mk (NodeAlgebra.nodeIdeal K))
  let : Epi r := ConcreteCategory.epi_of_surjective r Ideal.Quotient.mk_surjective
  let : Mono i := by
    change Mono (Scheme.Spec.map r.op)
    infer_instance
  apply (cancel_mono i).mp
  simp only [Category.assoc, i, nodeModelFieldProjection_plane, nodeOriginSection, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change NodeAlgebra.nodeResidue L (nodeCoefficientMap K L (zeroPoint K L f) x) =
    f (NodeAlgebra.nodeResidue K (Ideal.Quotient.mk (NodeAlgebra.nodeIdeal K) x))
  simp [nodeCoefficientMap, coefficientPlaneMap, groundMap, zeroPoint, NodeAlgebra.atOrigin]

/-- The point over the original split node origin is the new origin. -/
theorem nodeModelFieldProjection_eq_origin_iff (z : NodeModel L) :
    nodeModelFieldProjection K L f z = nodeOrigin K ↔ z = nodeOrigin L := by
  let b := Spec.map (CommRingCat.ofHom f)
  have hOuter : IsPullback (nodeOriginSection L ≫ nodeGround L) b b
      (nodeOriginSection K ≫ nodeGround K) := by
    simp only [nodeOriginSection_ground]
    exact IsPullback.of_id_fst
  have h := hOuter.of_right (nodeOriginSection_fieldProjection K L f)
    (nodeModelFieldProjection_isPullback K L f).flip
  constructor
  · intro hz
    rw [← nodeOriginSection_closedPoint K] at hz
    obtain ⟨v,hv,_⟩ := Scheme.exists_preimage_of_isPullback h z (IsLocalRing.closedPoint K) hz
    have hv' : v = IsLocalRing.closedPoint L := Subsingleton.elim _ _
    rwa [hv', nodeOriginSection_closedPoint L, eq_comm] at hv
  · rintro rfl
    rw [← nodeOriginSection_closedPoint L, ← Scheme.Hom.comp_apply,
      nodeOriginSection_fieldProjection, Scheme.Hom.comp_apply,
      show b (IsLocalRing.closedPoint L) = IsLocalRing.closedPoint K from Subsingleton.elim _ _,
      nodeOriginSection_closedPoint K]

end WP.AlgebraicGeometry.MarkedCurves
