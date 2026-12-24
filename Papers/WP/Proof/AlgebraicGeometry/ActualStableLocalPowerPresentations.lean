import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexChosenFrameBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerIdempotent

/-! The original logarithmic powers have fixed projective presentations over a local base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

variable [IsLocalRing R] [Algebra ℂ R]

/-- A free basis over a local complex algebra gives the identity idempotent. -/
theorem exists_actualStablePowerPresentations_of_local (hRange : 2 < 2 * g + n) :
    ∃ m, ActualStablePowerPresentations F m := by
  obtain ⟨m, hm⟩ := exists_actualStableComplexPower_chosenFrameBasis F hRange
  refine ⟨m, ?_⟩
  intro d hd
  obtain ⟨r, u, hu, _, hs, htest⟩ := hm d hd
  refine ⟨r, u, 1, one_mul _, hu, hs, ?_⟩
  intro T _ _
  refine ⟨(htest T).2.2, ?_⟩
  intro c
  rw [Matrix.map_one _ (map_zero (algebraMap R T)) (map_one (algebraMap R T)), Matrix.one_mulVec]
  constructor
  · intro h
    exact funext ((Fintype.linearIndependent_iff.mp (htest T).2.1) c h)
  · rintro rfl
    simp

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
