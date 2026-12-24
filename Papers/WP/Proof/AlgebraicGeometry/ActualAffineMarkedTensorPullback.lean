import Papers.WP.Proof.AlgebraicGeometry.AffineMarkedCanonicalBaseChange
import Mathlib.RingTheory.RingHom.Flat

/-! The actual marked affine base change with its unchanged tensor augmentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

private abbrev p := Spec.map (CommRingCat.ofHom (algebraMap R A))
private abbrev v := Spec.map (CommRingCat.ofHom (algebraMap R B))
private abbrev a := (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := A)).toRingHom
private abbrev e := Spec.map (CommRingCat.ofHom (a (R := R) (A := A) (B := B)))

/-- The actual affine curve pulled to a new affine base is the spectrum of
the genuine tensor product, in the order with the new base on the left. -/
def actualAffineMarkedTensorPullbackIso :
    pullback (p (R := R) (A := A)) (v (R := R) (B := B)) ≅ Spec (CommRingCat.of (B ⊗[R] A)) :=
  pullbackSymmetry _ _ ≪≫ pullbackSpecIso R B A

/-- The tensor-pullback isomorphism retains the original curve projection. -/
theorem actualAffineMarkedTensorPullbackIso_fst :
    (actualAffineMarkedTensorPullbackIso (R := R) (A := A) (B := B)).hom ≫ e = pullback.fst p v := by
  change ((pullbackSymmetry p v).hom ≫ (pullbackSpecIso R B A).hom) ≫ e = _
  have he : (pullbackSpecIso R B A).hom ≫ e = pullback.snd v p := pullbackSpecIso_hom_snd R B A
  rw [Category.assoc, he, pullbackSymmetry_hom_comp_snd]

/-- The tensor-pullback isomorphism retains the actual changed base. -/
theorem actualAffineMarkedTensorPullbackIso_snd :
    (actualAffineMarkedTensorPullbackIso (R := R) (A := A) (B := B)).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[R] A))) = pullback.snd p v := by
  change ((pullbackSymmetry p v).hom ≫ (pullbackSpecIso R B A).hom) ≫ _ = _
  rw [Category.assoc, pullbackSpecIso_hom_fst', pullbackSymmetry_hom_comp_fst]

/-- The original affine section pulls back to the spectrum of its literal
changed augmentation on the same tensor product. -/
theorem actualAffineMarkedTensorPullbackIso_mark (ε : A →ₐ[R] R)
    (s : Spec (CommRingCat.of B) ⟶ pullback (p (R := R) (A := A)) (v (R := R) (B := B)))
    (h₁ : s ≫ pullback.fst _ _ = v ≫ Spec.map (CommRingCat.ofHom ε.toRingHom))
    (h₂ : s ≫ pullback.snd _ _ = 𝟙 _) :
    s ≫ (actualAffineMarkedTensorPullbackIso (R := R) (A := A) (B := B)).hom =
      Spec.map (CommRingCat.ofHom (baseChangedAugmentation (T := B) ε).toRingHom) := by
  let d := actualAffineMarkedTensorPullbackIso (R := R) (A := A) (B := B)
  let η := baseChangedAugmentation (T := B) ε
  let k := Spec.map (CommRingCat.ofHom η.toRingHom)
  have hk : k ≫ e = v ≫ Spec.map (CommRingCat.ofHom ε.toRingHom) :=
    affineSection_tensorSquare_comm (T := B) ε
  have hk' : k ≫ Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[R] A))) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (η.commutes)
  apply (cancel_mono d.inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · have he : d.inv ≫ pullback.fst p v = e := by
      rw [← actualAffineMarkedTensorPullbackIso_fst, Iso.inv_hom_id_assoc]
    rw [Category.assoc, he, h₁, hk]
  · have he : d.inv ≫ pullback.snd p v = Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[R] A))) := by
      rw [← actualAffineMarkedTensorPullbackIso_snd, Iso.inv_hom_id_assoc]
    rw [Category.assoc, he, h₂, hk']

open Algebra.TensorProduct in
/-- Flat base change yields a flat map from the original curve ring to the
literal changed affine curve ring. -/
theorem actualAffineMarkedTensorPullback_flat [Module.Flat R B] :
    (a (R := R) (A := A) (B := B)).Flat := by
  let : Algebra A (B ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  let e' : (B ⊗[R] A) ≃ₐ[A] (A ⊗[R] B) :=
    { __ := Algebra.TensorProduct.comm R B A, commutes' := fun _ => rfl }
  exact (RingHom.flat_algebraMap_iff (R := A) (S := B ⊗[R] A)).mpr
    (Module.Flat.of_linearEquiv e'.toLinearEquiv)

end WP.AlgebraicGeometry.MarkedCurves
