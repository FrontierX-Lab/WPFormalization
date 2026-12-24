import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopTensor

/-! Both affine pinching charts are Cartesian after extending the field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
open TensorProduct
namespace Scalar

variable (L : Type) [Field L] [Algebra K L] (f l : B →ₐ[K] K)
local notation "D" => f.equalizer l
local notation "F" => baseChangedAugmentation (T := L) f
local notation "G" => baseChangedAugmentation (T := L) l
local notation "E" => AlgHom.equalizer (F) (G)

abbrev ringMap : pt (L ⊗[K] B) ⟶ pt B :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
    B →ₐ[K] L ⊗[K] B).toRingHom)

theorem ringMap_pb : IsPullback (ringMap (B := B) L) (Spec.algebraMap L (L ⊗[K] B))
    (Spec.algebraMap K B) (Spec.algebraMap K L) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct K L B)).flip

theorem ringMap_point : point (F) ≫ ringMap L = Spec.algebraMap K L ≫ point f :=
  affineSection_tensorSquare_comm (T := L) f

theorem point_ground : point (F) ≫ Spec.algebraMap L (L ⊗[K] B) = 𝟙 _ := by
  unfold point Spec.algebraMap
  rw [← Spec.map_comp,← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (F).commutes

def chart : pt E ≅ pt (L ⊗[K] D) :=
  Scheme.Spec.mapIso (equiv L f l).toRingEquiv.toCommRingCatIso.op

abbrev fromEq : pt E ⟶ pt D := (chart L f l).hom ≫ ringMap L

theorem chart_ground :
    (chart L f l).hom ≫ Spec.algebraMap L (L ⊗[K] D) = Spec.algebraMap L (E) := by
  change Spec.map (CommRingCat.ofHom (equiv L f l).toRingEquiv.toRingHom) ≫ _ = _
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (equiv L f l).commutes

theorem fromEq_pb : IsPullback (fromEq L f l) (Spec.algebraMap L (E))
    (Spec.algebraMap K (D)) (Spec.algebraMap K L) := by
  let H := ringMap_pb (K := K) (B := D) L
  refine IsPullback.of_iso_pullback ⟨?_⟩ (chart L f l ≪≫ H.isoPullback) ?_ ?_
  · unfold fromEq
    rw [Category.assoc,H.w,← Category.assoc,chart_ground]
  · rw [Iso.trans_hom,Category.assoc,H.isoPullback_hom_fst]
  rw [Iso.trans_hom,Category.assoc,H.isoPullback_hom_snd,chart_ground]

theorem square : Spec.algebraMap (E) (L ⊗[K] B) ≫ fromEq L f l =
    ringMap L ≫ Spec.algebraMap (D) B := by
  unfold fromEq ringMap
  change _ ≫ Spec.map (CommRingCat.ofHom (equiv L f l).toRingEquiv.toRingHom) ≫ _ = _
  unfold Spec.algebraMap
  rw [← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change inclusion L f l (1 ⊗ₜ[K] x) = 1 ⊗ₜ[K] (x : B)
  rw [inclusion,Algebra.TensorProduct.map_tmul]
  rfl

end Scalar

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
