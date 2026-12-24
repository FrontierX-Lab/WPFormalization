import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFibreMonogenicAlgebra

/-! The original affine residue algebra of an actual finite scheme map
is the literal tensor product of its original coefficient map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace TensorProduct
open WP.Geometry.GroundSections
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}}

private theorem residueImage_le {U : Y.Opens} {y : Y} (hy : y ∈ U) :
    (⊤ : (Spec (Y.residueField y)).Opens) ≤ (Y.fromSpecResidueField y) ⁻¹ᵁ U := by
  intro z _
  change Y.fromSpecResidueField y z ∈ U
  rwa [Y.fromSpecResidueField_apply]

/-- The original coefficient map at a point of a genuine affine open,
using its own scheme residue field. -/
def actualAffineFibreResidueMap (U : Y.Opens) (y : Y) (hy : y ∈ U) :
    Γ(Y, U) ⟶ Y.residueField y :=
  (Y.fromSpecResidueField y).appLE U ⊤ (residueImage_le hy) ≫
    (Scheme.ΓSpecIso (Y.residueField y)).hom

/-- The original affine residue map of a closed point is surjective. -/
theorem actualAffineFibreResidueMap_surjective (U : Y.Opens) (hU : IsAffineOpen U)
    (y : Y) (hy : y ∈ U) (hyClosed : IsClosed ({y} : Set Y)) :
    Function.Surjective (actualAffineFibreResidueMap U y hy).hom := by
  let g := Y.fromSpecResidueField y
  let : IsClosedImmersion g := isClosed_singleton_iff_isClosedImmersion.mp hyClosed
  have hTop : g ⁻¹ᵁ U = ⊤ := top_unique (residueImage_le hy)
  have hApp := g.app_surjective U hU
  have hEq : g.appLE U ⊤ (residueImage_le hy) =
      g.app U ≫ (Spec (Y.residueField y)).presheaf.map (eqToHom hTop.symm).op := by
    simp only [Scheme.Hom.appLE]
    rfl
  unfold actualAffineFibreResidueMap
  rw [hEq, CommRingCat.hom_comp, CommRingCat.hom_comp]
  refine (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (Y.residueField y)).hom).surjective.comp ?_
  exact (ConcreteCategory.bijective_of_isIso
    ((Spec (Y.residueField y)).presheaf.map (eqToHom hTop.symm).op)).surjective.comp hApp

private theorem fibre_preimage_top (f : X ⟶ Y) (U : Y.Opens) (y : Y) (hy : y ∈ U) :
    (⊤ : (f.fiber y).Opens) ≤ f.fiberι y ⁻¹ᵁ f ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, f.fiber_fac, Scheme.Hom.comp_preimage]
  exact (f.fiberToSpecResidueField y).preimage_top.ge.trans
    ((f.fiberToSpecResidueField y).preimage_mono (residueImage_le hy))

set_option maxHeartbeats 1800000 in
-- The four affine section maps are the literal maps on the original fibre square.
/-- Sections on the original finite scheme fibre are the actual scalar
extension of the original affine section ring along the residue map. -/
def actualFiniteAffineFibreTensorEquiv (f : X ⟶ Y) [IsFinite f]
    (U : Y.Opens) (hU : IsAffineOpen U) (y : Y) (hy : y ∈ U) :
    let F := f.fiber y
    let R := Γ(Y, U)
    let k := Y.residueField y
    let B := Γ(X, f ⁻¹ᵁ U)
    letI : Algebra R B := (f.app U).hom.toAlgebra
    letI : Algebra R k := (actualAffineFibreResidueMap U y hy).hom.toAlgebra
    letI : Algebra k Γ(F, ⊤) := groundAlgebra (K := k) (f.fiberToSpecResidueField y)
    (k ⊗[R] B) ≃ₐ[k] Γ(F, ⊤) := by
  let V := f ⁻¹ᵁ U
  let F := f.fiber y
  let p := f.fiberToSpecResidueField y
  let ι := f.fiberι y
  let v := Y.fromSpecResidueField y
  let k := Y.residueField y
  let R := Γ(Y, U)
  let B := Γ(X, V)
  let : Algebra R B := (f.app U).hom.toAlgebra
  let : Algebra R k := (actualAffineFibreResidueMap U y hy).hom.toAlgebra
  let : Algebra k Γ(F, ⊤) := groundAlgebra (K := k) p
  have hV : IsAffineOpen V := hU.preimage f
  let H := IsPullback.of_hasPullback f v
  have hW : (⊤ : F.Opens) = ι ⁻¹ᵁ V ⊓ p ⁻¹ᵁ (⊤ : (Spec k).Opens) := by
    rw [Scheme.Hom.preimage_top, inf_top_eq]
    exact (fibre_preimage_top f U y hy).antisymm le_top
  let hQ := (isIso_pushoutSection_iff H (residueImage_le hy) (le_rfl : V ≤ f ⁻¹ᵁ U) hW).mp
    (isIso_pushoutSection_of_isAffineOpen H (residueImage_le hy) le_rfl hW hU
      (isAffineOpen_top _) hV)
  have hP : IsPushout (f.app U) (actualAffineFibreResidueMap U y hy)
      (ι.appLE V ⊤ (fibre_preimage_top f U y hy)) (constants p) := by
    refine hQ.of_iso (Iso.refl R) (Iso.refl B) (Scheme.ΓSpecIso k) (Iso.refl Γ(F, ⊤))
      ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (f.appLE_eq_app.trans (Category.id_comp _).symm)
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · calc
        _ = p.appTop := (Category.comp_id _).trans p.appLE_eq_app
        _ = _ := (Iso.hom_inv_id_assoc (Scheme.ΓSpecIso k) p.appTop).symm
  let T := CommRingCat.isPushout_tensorProduct R k B
  let C := hP.flip
  let e := T.isoIsPushout _ _ C
  refine { __ := e.commRingCatIsoToRingEquiv, commutes' := fun a => ?_ }
  change e.hom (a ⊗ₜ[R] 1) = constants p a
  exact congrArg (fun m : k ⟶ Γ(F, ⊤) => m a) (T.inl_isoIsPushout_hom _ _ C)

end WP.AlgebraicGeometry.MarkedCurves
