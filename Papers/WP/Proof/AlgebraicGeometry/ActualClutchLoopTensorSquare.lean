import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopTensorSpec
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFibreCover

/-! The extended inclusion from the equalizer still presents the Cartesian local square. -/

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

theorem compatible : Spec.algebraMap (E) (L ⊗[K] B) ≫ Spec.algebraMap L (E) =
    Spec.algebraMap L (L ⊗[K] B) := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (E).val.commutes

theorem square_pb : IsPullback (Spec.algebraMap (E) (L ⊗[K] B)) (ringMap L)
    (fromEq L f l) (Spec.algebraMap (D) B) := by
  refine IsPullback.of_right ?_ (square L f l) (fromEq_pb L f l).flip
  have ha : Spec.algebraMap (D) B ≫ Spec.algebraMap K (D) = Spec.algebraMap K B := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (D).val.commutes
  rw [compatible,ha]
  exact (ringMap_pb L).flip

variable {S T U W : Scheme.{0}} {i : X ⟶ Y} {a : X ⟶ S}
    {q : Y ⟶ S} {b : T ⟶ S} {x : U ⟶ X} {v : U ⟶ T}

def raised (H : IsPullback x v a b) (hi : i ≫ q = a) : U ⟶ pullback q b :=
  pullback.lift (x ≫ i) v (by rw [Category.assoc,hi,H.w])

theorem raised_pb (H : IsPullback x v a b) (hi : i ≫ q = a) :
    IsPullback (raised H hi) x (pullback.fst q b) i := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q b).flip
  rw [hi,raised,pullback.lift_snd]
  exact H.flip

theorem raised_snd (H : IsPullback x v a b) (hi : i ≫ q = a) :
    raised H hi ≫ pullback.snd q b = v := pullback.lift_snd _ _ _

theorem raised_open (H : IsPullback x v a b) (hi : i ≫ q = a) [IsOpenImmersion i] :
    IsOpenImmersion (raised H hi) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (raised_pb H hi).flip inferInstance

end Scalar

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
