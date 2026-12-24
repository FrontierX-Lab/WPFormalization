import Papers.WP.Proof.AlgebraicGeometry.ActualGluedCurveFlatGeometricallyReduced
import Mathlib.RingTheory.Localization.BaseChange

/-! Flatness of the actual projection over an affine base can be checked after
its actual base localizations, with no assumptions on the original affine cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))

private abbrev Rₚ (p : Ideal R) [p.IsMaximal] := Localization.AtPrime p
private abbrev toBase (p : Ideal R) [p.IsMaximal] := Spec.algebraMap R (Rₚ p)

private theorem localize_open {Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]
    (p : Ideal R) [p.IsMaximal] (h : Flat (pullback.snd q (toBase p))) :
    Flat (pullback.fst (toBase p) (j ≫ q)) := by
  let g := toBase p
  let e := (pullbackSymmetry (j ≫ q) g).symm ≪≫ (pullbackRightPullbackFstIso q g j).symm
  have he : e.hom ≫ (pullback.snd j (pullback.fst q g) ≫ pullback.snd q g) =
      pullback.fst g (j ≫ q) := by
    change ((pullbackSymmetry (j ≫ q) g).inv ≫ (pullbackRightPullbackFstIso q g j).inv) ≫ _ = _
    rw [Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd, pullbackSymmetry_inv_comp_snd]
  let _ : Flat (pullback.snd q g) := h
  rw [← he]
  infer_instance

private theorem flat_spec {T : CommRingCat.{0}} (φ : CommRingCat.of R ⟶ T)
    (h : ∀ (p : Ideal R) [p.IsMaximal], Flat (pullback.fst (toBase p) (Spec.map φ))) :
    Flat (Spec.map φ) := by
  rw [Flat.SpecMap_iff]
  let _ := φ.hom.toAlgebra
  rw [RingHom.Flat]
  apply Module.flat_of_isLocalized_maximal (R := R) R T
    (fun p => Rₚ p ⊗[R] T) (fun p => TensorProduct.mk R (Rₚ p) T 1)
  intro p hp
  have hTensor : Flat (Spec.algebraMap (Rₚ p) (Rₚ p ⊗[R] T)) := by
    have hLoc : Flat (pullback.fst (Spec.algebraMap R (Rₚ p)) (Spec.algebraMap R T)) := h p
    have he := pullbackSpecIso_inv_fst' R (Rₚ p) T
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap (Rₚ p) (Rₚ p ⊗[R] T))))
    rw [← he]
    let _ := hLoc
    infer_instance
  let _ : Module.Flat (Rₚ p) (Rₚ p ⊗[R] T) :=
    RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hTensor)
  exact Module.Flat.trans R (Rₚ p) (Rₚ p ⊗[R] T)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 3500000 in
-- Use the original affine source chart and localize its coefficient module over the original base.
/-- If the actual base change to every maximal localization is flat, the original affine-base
projection is flat. -/
theorem actualAffineBase_flat_of_localizations
    (h : ∀ (p : Ideal R) [p.IsMaximal], Flat (pullback.snd q (toBase p))) : Flat q := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) X.affineCover).mpr
  intro i
  let j := X.affineCover.f i
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ q)
  change Flat (j ≫ q)
  rw [← hφ]
  apply flat_spec φ
  intro p hp
  rw [hφ]
  exact localize_open q j p (h p)

end WP.AlgebraicGeometry.MarkedCurves
