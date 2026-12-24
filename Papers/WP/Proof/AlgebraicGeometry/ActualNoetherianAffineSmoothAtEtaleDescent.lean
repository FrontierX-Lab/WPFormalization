import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSmoothDimensionOneDescent
import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies

/-! Smooth neighbourhood of an actual curve point over a noetherian affine scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry

namespace WP.Geometry.Prestable

/-- Smoothness of relative dimension one descends at the original point
from an actual smooth neighbourhood on an étale chart over a noetherian affine scheme. -/
theorem actualAffineGroundSmoothOpen_of_etaleLift
    {K : Type} [CommRing K] [IsNoetherianRing K] {X Z : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (e : Z ⟶ X) [Etale e] [SmoothOfRelativeDimension 1 (e ≫ q)] (z : Z) :
    ∃ (U : Scheme.{0}) (j : U ⟶ X), IsOpenImmersion j ∧
      (∃ y : U, j y = e z) ∧ SmoothOfRelativeDimension 1 (j ≫ q) := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens))
    (show e z ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hy, hVsub⟩ := exists_isAffineOpen_mem_and_subset (U := e ⁻¹ᵁ U) hx
  let A := Γ(X, U)
  let B := Γ(Z, V)
  let a := hU.fromSpec
  let b := hV.fromSpec
  have hRange : Set.range (b ≫ e) ⊆ Set.range a := by
    rw [hU.range_fromSpec]
    rintro _ ⟨k, rfl⟩
    apply hVsub
    change b k ∈ V
    have hk : b k ∈ Set.range hV.fromSpec := ⟨k, rfl⟩
    rwa [hV.range_fromSpec] at hk
  let d := IsOpenImmersion.lift a (b ≫ e) hRange
  have hda : d ≫ a = b ≫ e := IsOpenImmersion.lift_fac a (b ≫ e) hRange
  let : Etale (d ≫ a) := hda.symm ▸ inferInstanceAs (Etale (b ≫ e))
  let : Etale d := Etale.of_comp d a
  let α : CommRingCat.of K ⟶ A := Spec.preimage (a ≫ q)
  let β : A ⟶ B := Spec.preimage d
  have hα : Spec.map α = a ≫ q := Spec.map_preimage _
  have hβ : Spec.map β = d := Spec.map_preimage _
  let : Algebra K A := α.hom.toAlgebra
  let : Algebra A B := β.hom.toAlgebra
  let : Algebra K B := (β.hom.comp α.hom).toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' rfl
  have hαType : LocallyOfFiniteType (Spec.map α) := hα.symm ▸ inferInstanceAs (LocallyOfFiniteType (a ≫ q))
  let : Algebra.FiniteType K A :=
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hαType : α.hom.FiniteType)
  let : Algebra.Etale A B := (HasRingHomProperty.Spec_iff (P := @Etale)).mp (hβ ▸ inferInstanceAs (Etale d))
  have hAB : Spec.map (CommRingCat.ofHom (algebraMap K B)) = b ≫ e ≫ q := by
    change Spec.map (α ≫ β) = _
    rw [Spec.map_comp, hα, hβ, ← Category.assoc, hda, Category.assoc]
  have hB : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap K B) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mp
      (hAB ▸ HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1) b (e ≫ q) inferInstance)
  let p := hV.isoSpec.hom ⟨z, hy⟩
  have hp : b p = z := by
    change hV.fromSpec (hV.isoSpec.hom ⟨z, hy⟩) = _
    rw [← Scheme.Hom.comp_apply, hV.isoSpec_hom_fromSpec]
    rfl
  have hd : a (d p) = e z := by
    change (d ≫ a) p = e z
    rw [hda, Scheme.Hom.comp_apply, hp]
  obtain ⟨s, hNear, hStd⟩ := actualAffineSmoothDimensionOne_of_locally_noetherian_etaleLift (K := K) (A := A) p hB
  let C := Localization.Away s
  let w := Spec.map (CommRingCat.ofHom (algebraMap A C))
  let j := w ≫ a
  let : IsOpenImmersion w := IsOpenImmersion.of_isLocalization s
  have hd' : d p = PrimeSpectrum.comap (algebraMap A B) p := by
    rw [← hβ]
    rfl
  have hIn : d p ∈ Set.range w := by
    change d p ∈ Set.range (PrimeSpectrum.comap (algebraMap A C))
    rw [PrimeSpectrum.localization_away_comap_range C s, hd']
    exact hNear
  obtain ⟨t, ht⟩ := hIn
  have hSigma : j ≫ q = Spec.map (CommRingCat.ofHom ((algebraMap A C).comp (algebraMap K A))) := by
    rw [Category.assoc, ← hα, ← Spec.map_comp]
    rfl
  refine ⟨Spec (CommRingCat.of C), j, inferInstance, ⟨t, ?_⟩, ?_⟩
  · change a (w t) = e z
    rwa [ht]
  · rw [hSigma]
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    exact RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)) _ hStd

end WP.Geometry.Prestable
