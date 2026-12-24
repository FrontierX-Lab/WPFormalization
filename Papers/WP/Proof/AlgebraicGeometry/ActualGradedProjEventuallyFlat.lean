import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualHomogeneousLocalizationEventuallyFlat

/-! The literal Proj of an actual graded section algebra is flat when its large degrees are flat. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace WP.AlgebraicGeometry

/-- Every positive standard chart is flat if the sufficiently high graded pieces are flat. -/
theorem gradedProjToCoefficients_flat_of_eventuallyFlat
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (G : ℕ → Submodule R A) [GradedAlgebra G]
    (N : ℕ) (h : ∀ d, N ≤ d → Module.Flat R (G d)) :
    Flat (gradedProjToCoefficients G) := by
  let C := (Proj.affineOpenCover G).openCover
  apply IsZariskiLocalAtSource.of_openCover (P := @Flat) (f := gradedProjToCoefficients G) C
  intro j
  let d : ℕ := j.1
  let a : G d := j.2
  let L := HomogeneousLocalization.Away G a.val
  let hR : ∀ r : R, ((algebraMap R (G 0) r : G 0) : A) = algebraMap R A r := fun _ => rfl
  let : Algebra R L := ((algebraMap (G 0) L).comp (algebraMap R (G 0))).toAlgebra
  let _ : Module.Flat R L := homogeneousLocalization_flat_of_eventuallyFlat G a.property N
    j.1.property hR h
  change Flat (Proj.awayι G a.val a.property j.1.property ≫ gradedProjToCoefficients G)
  rw [gradedProjToCoefficients, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap R L)))
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

end WP.AlgebraicGeometry
