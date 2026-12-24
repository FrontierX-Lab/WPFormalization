import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopStable
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineMarkedTensorPullback

/-! The two-point affine equalizer commutes with field extension. -/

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

abbrev inclusion : (L ⊗[K] D) →ₐ[L] L ⊗[K] B :=
  Algebra.TensorProduct.map (AlgHom.id L L) (D).val

theorem inclusion_exact (x : L ⊗[K] B) :
    (F) x = (G) x ↔ ∃ y, inclusion L f l y = x := by
  let w := f.toLinearMap - l.toLinearMap
  have hw : Function.Exact (D).val.toLinearMap w := by
    intro y
    change f y - l y = 0 ↔ ∃ t : D, (t : B) = y
    rw [sub_eq_zero]
    exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,by rintro ⟨t,rfl⟩; exact t.property⟩
  let e := Algebra.TensorProduct.rid K L L
  have he : e (w.lTensor L x) = (F) x - (G) x := by
    induction x using TensorProduct.inductionOn with
    | tmul u y =>
      unfold e
      rw [LinearMap.lTensor_tmul,Algebra.TensorProduct.rid_tmul,
        baseChangedAugmentation_tmul,baseChangedAugmentation_tmul]
      exact sub_smul (f y) (l y) u
    | add a b ha hb =>
      rw [map_add,map_add,ha,hb,map_add,map_add,add_sub_add_comm]
  rw [← sub_eq_zero,← he,EmbeddingLike.map_eq_zero_iff]
  exact Module.Flat.lTensor_exact L hw x

def toEqualizer : (L ⊗[K] D) →ₐ[L] E :=
  (inclusion L f l).codRestrict (E) (fun x => (inclusion_exact L f l _).mpr ⟨x,rfl⟩)

theorem bijective : Function.Bijective (toEqualizer L f l) := by
  constructor
  · intro x y h
    have hi : Function.Injective (D).val.toLinearMap := Subtype.val_injective
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := L) _ hi
      (congrArg Subtype.val h)
  intro x
  obtain ⟨y,hy⟩ := (inclusion_exact L f l x.val).mp x.property
  exact ⟨y,Subtype.ext hy⟩

def equiv : (L ⊗[K] D) ≃ₐ[L] E := AlgEquiv.ofBijective _ (bijective L f l)

theorem distinct (h : f ≠ l) : (F) ≠ (G) := by
  intro e
  apply h
  ext x
  apply (algebraMap K L).injective
  have he := DFunLike.congr_fun e ((1 : L) ⊗ₜ[K] x)
  simpa only [baseChangedAugmentation_tmul,Algebra.smul_def,mul_one] using he

end Scalar

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
