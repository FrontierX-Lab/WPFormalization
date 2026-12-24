import Papers.WP.Proof.Topology.TrueBigonSingularEuler
import Papers.WP.Proof.Geometry.ActualCompactConvexNoCrosscap

/-!
The genuine coherent normalizer gives the bigon a sphere-or-admissible-orientable model.
Independent actual singular Euler computations exclude the latter via real homeomorphisms.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.TrueSphereEuler

open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.FiniteCyclicFaceOrientation

/-- Any actual homeomorphism to an admissible orientable model contradicts true singular Euler. -/
theorem bigon_not_orientable (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    IsEmpty (Bigon ≃ₜ Quot (OrientableRel p b)) := by
  refine ⟨fun e => ?_⟩
  have h0 := RationalHomology.finrank_eq_of_homotopyEquiv e.toHomotopyEquiv 0
  have h1 := RationalHomology.finrank_eq_of_homotopyEquiv e.toHomotopyEquiv 1
  have h2 := RationalHomology.finrank_eq_of_homotopyEquiv e.toHomotopyEquiv 2
  have hb := bigon_singular_euler
  rw [h0, h1, h2] at hb
  have ho := CanonicalOrientableEuler.orientable_singular_euler p b hvalid
  omega

/-- The dichotomy is consumed from the real move-chain normalizer, not guessed from a name. -/
theorem bigon_has_sphere : Nonempty (Bigon ≃ₜ SphereRepresentative) := by
  have h := coherent_hasOrientableRepresentative bigonMatching.presentation
    (bigonMatching.presentation_valid (by decide)) bigonMatching.presentation_connected
    (matching_coherent bigonMatching)
  rcases h with ⟨e⟩ | ⟨p, b, hvalid, ⟨e⟩⟩
  · exact ⟨(bigonMatching.presentationRealizationHomeomorph (by decide)).symm.trans e.some⟩
  · exact False.elim ((bigon_not_orientable p b hvalid).false
      ((bigonMatching.presentationRealizationHomeomorph (by decide)).symm.trans e))

/-- A constructed homeomorphism from the real swapped-bigon quotient to the R^3 unit sphere. -/
def bigonSphereHomeomorph : Bigon ≃ₜ SphereRepresentative := bigon_has_sphere.some

/-- Genuine singular-homology maps induced by that same actual homeomorphism. -/
def sphereHomologyIso (n : ℕ) :
    RationalHomology.group Bigon n ≅ RationalHomology.group SphereRepresentative n :=
  RationalHomology.homotopyEquivIso bigonSphereHomeomorph.toHomotopyEquiv n

theorem sphere_homology_finite (n : ℕ) :
    Module.Finite ℚ (RationalHomology.group SphereRepresentative n) := by
  have := bigon_homology_finite n
  exact (sphereHomologyIso n).toLinearEquiv.finiteDimensional

theorem sphere_homology_higher_zero (n : ℕ) :
    CategoryTheory.Limits.IsZero (RationalHomology.group SphereRepresentative (n + 3)) :=
  (bigon_homology_higher_zero n).of_iso (sphereHomologyIso (n + 3)).symm

/-- The actual rational singular Euler characteristic of the genuine R^3 unit sphere. -/
theorem sphere_singular_euler :
    (Module.finrank ℚ (RationalHomology.group SphereRepresentative 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group SphereRepresentative 1) +
      Module.finrank ℚ (RationalHomology.group SphereRepresentative 2) = 2 := by
  have h0 := RationalHomology.finrank_eq_of_homotopyEquiv bigonSphereHomeomorph.toHomotopyEquiv 0
  have h1 := RationalHomology.finrank_eq_of_homotopyEquiv bigonSphereHomeomorph.toHomotopyEquiv 1
  have h2 := RationalHomology.finrank_eq_of_homotopyEquiv bigonSphereHomeomorph.toHomotopyEquiv 2
  rw [← h0, ← h1, ← h2]
  exact bigon_singular_euler

end WP.Topology.TrueSphereEuler
