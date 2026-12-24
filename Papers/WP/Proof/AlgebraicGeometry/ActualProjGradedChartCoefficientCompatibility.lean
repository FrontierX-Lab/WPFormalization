import Papers.WP.Proof.AlgebraicGeometry.ActualGradedAwayZero
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback

/-! Coefficient compatibility for projective morphisms glued from actual graded affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A B ι : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
  {G : ℕ → Submodule R A} {H : ℕ → Submodule R B} [GradedAlgebra G] [GradedAlgebra H]
  (f : G →+*ᵍ H)

private abbrev scalars {C : Type} [CommRing C] [Algebra R C]
    (E : ℕ → Submodule R C) [GradedAlgebra E] (s : C) : R →+* Away E s :=
  (fromZeroRingHom E _).comp (algebraMap R (E 0))

private theorem chart_over {C : Type} [CommRing C] [Algebra R C]
    (E : ℕ → Submodule R C) [GradedAlgebra E] {n : ℕ} {r : C} (hr : r ∈ E n) (hn : 0 < n) :
    Proj.awayι E r hr hn ≫ gradedProjToCoefficients E =
      Spec.map (CommRingCat.ofHom (scalars E r)) := by
  rw [gradedProjToCoefficients, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

set_option maxHeartbeats 1000000 in
-- The chosen actual affine charts carry the same original degree-zero structure homomorphism.
/-- A map given by the original graded chart maps on an actual standard cover
commutes with the source and target coefficient structure morphisms. -/
theorem actualProjGradedMap_of_chartCompatibility_over {g : Proj H ⟶ Proj G}
    (hBase : ∀ r, f (algebraMap R A r) = algebraMap R B r)
    (d : ι → ℕ) (s : ι → A) (hs : ∀ j, s j ∈ G (d j)) (hd : ∀ j, 0 < d j)
    (hCover : ∀ x : Proj H, ∃ j, x ∈ Proj.basicOpen H (f (s j)))
    (hMap : ∀ j, Proj.awayι H (f (s j)) (f.map_mem (hs j)) (hd j) ≫ g =
      Spec.map (CommRingCat.ofHom (Away.map f (s j))) ≫ Proj.awayι G (s j) (hs j) (hd j)) :
    g ≫ gradedProjToCoefficients G = gradedProjToCoefficients H := by
  let v (j : ι) := Proj.awayι H (f (s j)) (f.map_mem (hs j)) (hd j)
  let U : (Proj H).OpenCover := Scheme.Cover.mkOfCovers ι _ v (fun y => by
    obtain ⟨j, hj⟩ := hCover y
    refine ⟨j, ?_⟩
    change y ∈ (v j).opensRange
    rwa [Proj.opensRange_awayι]) (fun _ => inferInstance)
  apply U.hom_ext
  intro j
  change ι at j
  change v j ≫ g ≫ gradedProjToCoefficients G = v j ≫ gradedProjToCoefficients H
  dsimp only [v]
  rw [← Category.assoc, hMap j, Category.assoc, chart_over G (hs j) (hd j),
    chart_over H (r := f (s j)) (f.map_mem (hs j)) (hd j), ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change Away.map f (s j) (fromZeroRingHom G _ (algebraMap R (G 0) a)) =
    fromZeroRingHom H _ (algebraMap R (H 0) a)
  rw [actualAwayMap_fromZeroRingHom f (hs j)]
  congr 1
  apply Subtype.ext
  exact hBase a

end WP.AlgebraicGeometry.MarkedCurves
