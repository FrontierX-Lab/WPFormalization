import Papers.WP.Proof.External.Classical.ActualDiagonalConstants

/-! Minimal polynomials of algebraic constants cannot drop in degree
after extension to a function field with no new constants. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.NefFoundations.Hyperplane

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [IsIntegrallyClosedIn K F]
  [Field E] [Algebra K E] [Algebra F E] [IsScalarTower K F E]

/-- A monic factor of a base polynomial has integral coefficients, hence descends.
Applied to a minimal polynomial, this gives equality after extension. -/
theorem minpoly_of_constants (F : Type) [Field F] [Algebra K F] [IsIntegrallyClosedIn K F]
    [Algebra F E] [IsScalarTower K F E] {x : E} (hx : IsIntegral K x) :
    minpoly F x = (minpoly K x).map (algebraMap K F) := by
  have hm := minpoly.monic hx
  have hm' : (minpoly F x).Monic := minpoly.monic hx.tower_top
  have hd : minpoly F x ∣ (minpoly K x).map (algebraMap K F) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap, minpoly.aeval]
  have hl : minpoly F x ∈ lifts (algebraMap K F) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_coeff_of_dvd _ _ hm hm' hd n)
  obtain ⟨p, hp, _, hp'⟩ := lifts_and_natDegree_eq_and_monic hl hm'
  have hpx : aeval x p = 0 := by
    rw [← aeval_map_algebraMap F, hp, minpoly.aeval]
  have he : p = minpoly K x := by
    apply minpoly.unique K x hp' hpx
    intro q hq hqx
    rw [← hp'.degree_map (algebraMap K F), hp, ← hq.degree_map (algebraMap K F)]
    apply minpoly.min _ _ (hq.map _)
    rw [aeval_map_algebraMap, hqx]
  rw [← he, hp]

end WP.NefFoundations.Hyperplane
