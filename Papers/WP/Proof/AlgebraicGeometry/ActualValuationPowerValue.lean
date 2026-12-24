import Papers.WP.Proof.AlgebraicGeometry.ActualTwoPullbackCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTargetSectionMap

/-! Evaluate the actual pulled homogeneous coefficients over an affine valuation test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

variable {X : Scheme.{0}} {M : X.Modules} {ι : Type} {d : ℕ}
    {B L : Type} [CommRing B] [CommRing L] [Algebra B L]

private theorem affine_image {U : X.Opens} (hU : IsAffineOpen U)
    (a : Spec (CommRingCat.of B) ⟶ X) (f : Spec (CommRingCat.of L) ⟶ X)
    (ha : a ⁻¹ᵁ U = ⊤) (hf : f ⁻¹ᵁ U = ⊤) (hs : Spec.algebraMap B L ≫ a = f) :
    affineTargetSectionMap f hf =
      affineTargetSectionMap a ha ≫ CommRingCat.ofHom (algebraMap B L) := by
  let k := affineTargetSectionMap a ha ≫ CommRingCat.ofHom (algebraMap B L)
  have hk : Spec.map k ≫ hU.fromSpec = f := by
    unfold k
    rw [Spec.map_comp, Category.assoc, specMap_affineTargetSectionMap a ha hU]
    exact hs
  exact (affineTargetSectionMap_eq_preimage f hf hU (Spec.map k) hk).trans (Spec.preimage_map k)

theorem topValue_image (O : ι → X.Opens) (I : Atlas M O) (x : powerAt O I d)
    (a : Spec (CommRingCat.of B) ⟶ X) (f : Spec (CommRingCat.of L) ⟶ X)
    (hs : Spec.algebraMap B L ≫ a = f) (i : ι) (hO : IsAffineOpen (O i))
    (ha : a ⁻¹ᵁ (⊤ ⊓ O i) = ⊤) (hi : ⊤ ≤ f ⁻¹ᵁ O i) :
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom (topValue O I f x i hi) =
      algebraMap B L (affineTargetSectionMap a ha (x.val i)) := by
  have h : IsAffineOpen (⊤ ⊓ O i : X.Opens) := by rw [top_inf_eq]; exact hO
  have ht : f ⁻¹ᵁ (⊤ ⊓ O i) = ⊤ := eq_top_iff.mpr (le_inf le_top hi)
  exact ConcreteCategory.congr_hom (affine_image h a f ha ht hs) (x.val i)

theorem inverse_top {U : X.Opens} (a : Spec (CommRingCat.of B) ⟶ X)
    (f : Spec (CommRingCat.of L) ⟶ X) (hs : Spec.algebraMap B L ≫ a = f)
    (ha : a ⁻¹ᵁ U = ⊤) : ⊤ ≤ f ⁻¹ᵁ U := by
  subst f
  change ⊤ ≤ Spec.algebraMap B L ⁻¹ᵁ (a ⁻¹ᵁ U)
  rw [ha]
  exact le_rfl

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
