import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangent
import Papers.WP.Proof.AlgebraicGeometry.AffineSectionConormalAssociated

/-! The intrinsic cotangent of an actual stable mark in an affine chart of its curve. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Factoring the original closed mark through any actual open chart
preserves its intrinsic conormal on the entire base. -/
def stableMarkedCotangent_openChartIso {S U : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (j : Fin n)
    (u : U ⟶ F.prestable.curve) [IsOpenImmersion u] (t : S ⟶ U)
    (h : t ≫ u = F.prestable.marks j) : markedCotangent F j ≅ conormal t := by
  let p := F.prestable.projection
  let σ := F.prestable.marks j
  letI : IsClosedImmersion σ := stableMarked_section_isClosedImmersion F j
  letI : IsClosedImmersion (t ≫ u) := h.symm ▸ inferInstanceAs (IsClosedImmersion σ)
  letI : IsClosedImmersion t := IsClosedImmersion.of_comp t u
  have ht : t ≫ (u ≫ p) = 𝟙 S := by
    rw [← Category.assoc, h]
    exact F.prestable.section_eq j
  have hsq : t ≫ u = 𝟙 S ≫ σ := h.trans (Category.id_comp _).symm
  have hp : IsPullback t (𝟙 S) u σ := BaseChange.sectionChart_isPullback p σ
    (F.prestable.section_eq j) (u ≫ p) t ht (𝟙 S) u (Category.comp_id _).symm hsq
  let f := conormalMap σ t u (𝟙 S) hsq
  have hf : IsIso f := BaseChange.openConormalMap_isIso _ _ _ _ hsq hp
  exact ((Scheme.Modules.pullbackId S).app (markedCotangent F j)).symm ≪≫ @asIso _ _ _ _ f hf

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (ε : A →ₐ[R] R)
variable {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (j : Fin n)
variable (u : Spec (CommRingCat.of A) ⟶ F.prestable.curve) [IsOpenImmersion u]

/-- Read the actual stable marked sheaf as the associated augmentation
conormal whenever its original section lands in the indicated affine chart. -/
def stableMarkedCotangent_affineChartIso
    (h : Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ u = F.prestable.marks j) :
    markedCotangent F j ≅ tilde (ModuleCat.of R (RingHom.ker ε.toRingHom).Cotangent) :=
  stableMarkedCotangent_openChartIso F j u _ h ≪≫ affineSectionConormalAssociatedIso ε

/-- The actual stable marked sheaf is a trivial line in such a smooth
relative-dimension-one affine section chart. -/
theorem stableMarkedCotangent_affineChart_trivialization [Nontrivial A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 R A]
    (h : Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ u = F.prestable.marks j) :
    Nonempty (markedCotangent F j ≅ unit (Spec (CommRingCat.of R))) := by
  obtain ⟨e⟩ := affineSectionConormal_trivialization ε
  exact ⟨stableMarkedCotangent_openChartIso F j u _ h ≪≫ e⟩

/-- The original stable marked sheaf becomes a trivial line after restriction
to an affine open for which the Cartesian curve has the given smooth chart. -/
theorem stableMarkedCotangent_openAffineChart_trivialization {S : Scheme.{0}}
    (G : StableMarkedCurveFamily S g n) (k : Fin n)
    (f : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion f]
    (v : Spec (CommRingCat.of A) ⟶ (cartesianStableFamily G f).prestable.curve)
    [IsOpenImmersion v] [Nontrivial A] [Algebra.IsStandardSmoothOfRelativeDimension 1 R A]
    (h : Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ v =
      (cartesianStableFamily G f).prestable.marks k) :
    Nonempty ((Scheme.Modules.pullback f).obj (markedCotangent G k) ≅ unit (Spec (CommRingCat.of R))) := by
  have hf := stableMarkedCotangent_openBaseChange_isIso G f k
  obtain ⟨e⟩ := stableMarkedCotangent_affineChart_trivialization ε (cartesianStableFamily G f) k v h
  exact ⟨@asIso _ _ _ _ (stableMarkedCotangent_baseChangeMap G f k) hf ≪≫ e⟩

end WP.AlgebraicGeometry.MarkedCurves
