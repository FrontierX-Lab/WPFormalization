import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedGenericUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! From a finite reduced affine chart to the generic étale open of the original map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover

variable {R A : Type} [CommRing R] [IsDomain R] [CharZero R] [CommRing A]
    [_root_.IsReduced A] [Algebra R A] [Module.Finite R A]
    {X Y : Scheme.{0}}

private theorem restrict_etale (f : X ⟶ Y) {T : Scheme.{0}} (j : T ⟶ X)
    [IsOpenImmersion j] [Etale (j ≫ f)] (U : Y.Opens) (hu : (f ⁻¹ᵁ U : Set X) ⊆ Set.range j) :
    Etale (f ∣_ U) := by
  have h : Set.range (f ⁻¹ᵁ U).ι ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact hu x.property
  let k := IsOpenImmersion.lift j (f ⁻¹ᵁ U).ι h
  have hk : k ≫ j = (f ⁻¹ᵁ U).ι := IsOpenImmersion.lift_fac _ _ _
  let _ : IsOpenImmersion k := by
    let _ : IsOpenImmersion (k ≫ j) := hk.symm ▸ inferInstanceAs (IsOpenImmersion (f ⁻¹ᵁ U).ι)
    exact IsOpenImmersion.of_comp k j
  let _ : Etale ((f ∣_ U) ≫ U.ι) := by
    rw [morphismRestrict_ι, ← hk, Category.assoc]
    infer_instance
  exact Etale.of_comp _ U.ι

set_option maxHeartbeats 1200000 in
-- Localize the given affine chart and keep track of its image on the original source.
/-- Over a nonempty open of the affine base chart the original morphism is étale;
the same assertion holds on every smaller open. -/
theorem affine_generic_etale (f : X ⟶ Y) [Flat f] [LocallyOfFinitePresentation f]
    (j : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion j]
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ f = Spec.algebraMap R A ≫ j)
    (hc : ∀ x, f x ∈ Set.range j → x ∈ Set.range i) :
    ∃ U : Y.Opens, (U : Set Y).Nonempty ∧ ∀ V ≤ U, Etale (f ∣_ V) := by
  obtain ⟨r,hr,hu⟩ := exists_unramified_away R A
  let D := Localization.Away (algebraMap R A r)
  let w := Spec.algebraMap A D
  let _ : IsOpenImmersion w := IsOpenImmersion.of_isLocalization (algebraMap R A r)
  have hw : w ≫ Spec.algebraMap R A = Spec.algebraMap R D := by
    unfold w Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R A D).symm)
  let _ : FormallyUnramified (Spec.algebraMap R D) :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr
      (RingHom.formallyUnramified_algebraMap.mpr hu)
  let _ : FormallyUnramified ((w ≫ i) ≫ f) := by
    rw [Category.assoc, hi, ← Category.assoc, hw]
    exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance inferInstance
  let _ : Etale ((w ≫ i) ≫ f) := Etale.of_formallyUnramified_of_flat _
  let B : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen r
  let η : PrimeSpectrum R := ⟨⊥,inferInstance⟩
  have hη : η ∈ B := hr
  refine ⟨j ''ᵁ B, ⟨j η, η, hη, rfl⟩, ?_⟩
  intro V hV
  apply restrict_etale f (w ≫ i) V
  intro x hx
  obtain ⟨y,hy,he⟩ := hV (show f x ∈ V from hx)
  obtain ⟨a,rfl⟩ := hc x ⟨y,he⟩
  have hy' : y = Spec.algebraMap R A a := by
    apply j.isOpenEmbedding.injective
    exact he.trans (congrArg (fun u : Spec (CommRingCat.of A) ⟶ Y => u a) hi)
  rw [hy'] at hy
  have ha : a ∈ Set.range w := by
    change a ∈ Set.range (PrimeSpectrum.comap (algebraMap A D))
    rw [PrimeSpectrum.localization_away_comap_range D (algebraMap R A r)]
    exact hy
  obtain ⟨z,rfl⟩ := ha
  exact ⟨z,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
