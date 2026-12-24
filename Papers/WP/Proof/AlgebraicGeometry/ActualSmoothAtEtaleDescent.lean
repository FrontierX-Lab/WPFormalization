import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSmoothDimensionOneDescent
import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies

/-! Smooth neighbourhood of an actual field-curve point from an étale lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry

namespace WP.Geometry.Prestable

/-- Smoothness of relative dimension one descends at the original point
from an actual smooth neighbourhood on an étale field-curve chart. -/
theorem actualSmoothAt_of_etaleLift {K : Type} [Field K] {X Z : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (e : Z ⟶ X) [Etale e] (z : Z) (h : SmoothAt (e ≫ q) z) :
    SmoothAt q (e z) := by
  obtain ⟨Z₀, j₀, hj₀, z₀, h₀, hs⟩ := h
  let : IsOpenImmersion j₀ := hj₀
  let e₀ := j₀ ≫ e
  let : SmoothOfRelativeDimension 1 (e₀ ≫ q) := by
    simpa only [e₀, Category.assoc] using hs
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens))
    (show e₀ z₀ ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hy, hVsub⟩ := exists_isAffineOpen_mem_and_subset (U := e₀ ⁻¹ᵁ U) hx
  let A := Γ(X, U)
  let B := Γ(Z₀, V)
  let a := hU.fromSpec
  let b := hV.fromSpec
  have hRange : Set.range (b ≫ e₀) ⊆ Set.range a := by
    rw [hU.range_fromSpec]
    rintro _ ⟨k, rfl⟩
    apply hVsub
    change b k ∈ V
    have hk : b k ∈ Set.range hV.fromSpec := ⟨k, rfl⟩
    rwa [hV.range_fromSpec] at hk
  let d := IsOpenImmersion.lift a (b ≫ e₀) hRange
  have hda : d ≫ a = b ≫ e₀ := IsOpenImmersion.lift_fac a (b ≫ e₀) hRange
  let : Etale (d ≫ a) := hda.symm ▸ inferInstanceAs (Etale (b ≫ e₀))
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
  have hAB : Spec.map (CommRingCat.ofHom (algebraMap K B)) = b ≫ e₀ ≫ q := by
    change Spec.map (α ≫ β) = _
    rw [Spec.map_comp, hα, hβ, ← Category.assoc, hda, Category.assoc]
  have hB : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap K B) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mp
      (hAB ▸ HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1) b (e₀ ≫ q) inferInstance)
  let p := hV.isoSpec.hom ⟨z₀, hy⟩
  have hp : b p = z₀ := by
    change hV.fromSpec (hV.isoSpec.hom ⟨z₀, hy⟩) = _
    rw [← Scheme.Hom.comp_apply, hV.isoSpec_hom_fromSpec]
    rfl
  have hd : a (d p) = e z := by
    change (d ≫ a) p = e z
    rw [hda, Scheme.Hom.comp_apply, hp]
    change e (j₀ z₀) = e z
    rw [h₀]
  obtain ⟨s, hNear, hStd⟩ := actualAffineSmoothDimensionOne_of_locally_etaleLift (K := K) (A := A) p hB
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
  refine ⟨Spec (CommRingCat.of C), j, inferInstance, t, ?_, ?_⟩
  · change a (w t) = e z
    rwa [ht]
  · rw [hSigma]
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    exact RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)) _ hStd

end WP.Geometry.Prestable
