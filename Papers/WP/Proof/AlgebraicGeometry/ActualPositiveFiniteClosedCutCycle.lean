import Papers.WP.Proof.AlgebraicGeometry.ActualCurveCartierCutFinite

/-! A nonempty finite closed cut has positive intrinsic cycle degree. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

universe u

/-- The degree includes the scheme multiplicities of the original cut. -/
theorem actualFiniteClosedSubschemeCycle_degree_pos
    {K : Type u} [Field K] {Z X : Scheme.{u}} [Nonempty Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    [IsFinite (i ≫ p)] : 0 < actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) := by
  let f := i ≫ p
  let : Flat f := actualFiniteOverField_flat f
  let y : Spec (CommRingCat.of K) := default
  rw [actualFiniteClosedSubschemeCycle_degree i p y]
  obtain ⟨z⟩ := ‹Nonempty Z›
  have hy : f z = y := Subsingleton.elim _ _
  have hRank := f.one_le_finrank_map z
  rw [hy] at hRank
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hRank

end WP.AlgebraicGeometry
