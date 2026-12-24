import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedPolynomialSectionMap
import Papers.WP.Proof.AlgebraicGeometry.ActualGradedAwayZero

/-! The exact homogeneous coordinate map on an original section-ring chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A]
  (G : ℕ → Submodule R A) [GradedAlgebra G] (d : ℕ) (v : ι → G d)

private abbrev H := weightedHomogeneousSubmodule R (fun _ : ι => d)
local instance : GradedAlgebra (H (R := R) (ι := ι) d) := weightedGradedAlgebra _ _
local notation "W" => H (R := R) (ι := ι) d
private abbrev polynomialMap : W →+*ᵍ G :=
  actualWeightedPolynomialSectionMap G (fun _ => d) (fun j => (v j).val) (fun j => (v j).property)

private abbrev chartScalars {B : Type} [CommRing B] [Algebra R B]
    (E : ℕ → Submodule R B) [GradedAlgebra E] (r : B) : R →+* Away E r :=
  (fromZeroRingHom E _).comp (algebraMap R (E 0))

set_option maxHeartbeats 1000000 in
-- Compare the same actual degree-zero ratios as ring maps on constants and variables.
/-- If the affine coordinate ratios generate the original source chart,
the projective homogeneous chart map from the same coordinates is surjective. -/
theorem actualWeightedSectionChartMap_surjective (s : MvPolynomial ι R) (hs : s ∈ W d) :
    let f := polynomialMap G d v
    letI : Algebra R (Away G (f s)) := (chartScalars G (f s)).toAlgebra
    Function.Surjective
      (aeval (R := R) (fun j => Away.mk G (f.map_mem hs) 1 (v j).val
        (by simpa only [one_nsmul] using (v j).property))) →
      Function.Surjective (Away.map f s) := by
  intro f hb
  let : Algebra R (Away G (f s)) := (chartScalars G (f s)).toAlgebra
  let : Algebra R (Away W s) := (chartScalars W s).toAlgebra
  let P := MvPolynomial ι R
  let a : P →ₐ[R] Away W s :=
    aeval (fun j => Away.mk W hs 1 (X j) (by
      rw [one_nsmul]
      exact isWeightedHomogeneous_X R (fun _ : ι => d) j))
  let b : P →ₐ[R] Away G (f s) :=
    aeval (fun j => Away.mk G (f.map_mem hs) 1 (v j).val
      (by simpa only [one_nsmul] using (v j).property))
  have h : (Away.map f s).comp a.toRingHom = b.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change Away.map f s (a (C c)) = b (C c)
      rw [show a (C c) = algebraMap R (Away W s) c from a.commutes c,
        show b (C c) = algebraMap R (Away G (f s)) c from b.commutes c]
      change Away.map f s (fromZeroRingHom W _ (algebraMap R (W 0) c)) =
        fromZeroRingHom G _ (algebraMap R (G 0) c)
      rw [actualAwayMap_fromZeroRingHom f hs]
      congr 1
      apply Subtype.ext
      change MvPolynomial.aeval (fun i => (v i).val) (C c) = algebraMap R A c
      exact (MvPolynomial.aeval (fun i => (v i).val)).commutes c
    · intro j
      change Away.map f s (a (X j)) = b (X j)
      dsimp only [a, b]
      rw [aeval_X, aeval_X, Away.map_mk]
      have hX := actualWeightedPolynomialSectionMap_X G (fun _ : ι => d)
        (fun i => (v i).val) (fun i => (v i).property) j
      exact (congrArg (fun x : G (1 • d) => Away.mk G (f.map_mem hs) 1 x.val x.property)
        (show (⟨f (X j), by
          rw [show f (X j) = (v j).val from hX, one_nsmul]
          exact (v j).property⟩ : G (1 • d)) =
          ⟨(v j).val, by rw [one_nsmul]; exact (v j).property⟩ from Subtype.ext hX))
  have hs₀ : Function.Surjective ((Away.map f s).comp a.toRingHom) := by
    rw [h]
    exact hb
  exact Function.Surjective.of_comp hs₀

end WP.AlgebraicGeometry.MarkedCurves
