import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointPsiBase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointGenericAutomorphism
import Papers.WP.Proof.External.IntersectionTheory

/-! The actual genus-one top cotangent pairing and the frozen pure intersection bracket. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory MeasureTheory
open scoped BigOperators ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] complexStableOnePointCohomologyCommRing

/-- On each coarse class, the integral uses the marked automorphisms of its chosen
original stable family. This is the top pairing of the actual marked cotangent class. -/
theorem actualStableOnePointCotangentPairing_baseOne_eq_orbifoldIntegral
    (F : ComplexStableOnePointClass → ComplexStableOnePointFamily)
    (hF : ∀ c, Quotient.mk (isIsomorphicSetoid ComplexStableOnePointFamily) (F c) = c) :
    complexStableOnePointOrbifoldPairing
      (∏ i : Fin 1, (actualStableOnePointCotangentClass i) ^ (1 : ℕ)) =
      (∫⁻ c, (Nat.card (F c ⟶ F c) : ℝ≥0∞)⁻¹
        ∂complexStableOnePointOrdinaryCurvatureMeasure).toReal := by
  rw [complexStableOnePoint_integral_inverseAutomorphismCard F hF]
  simpa only [Fin.prod_univ_one, pow_one, actualStableOnePointCotangentClass] using
    complexStableOnePointCotangentPairing_eq_curvatureIntegral

/-- The actual fixed-type integral gives the frozen pure bracket for every top exponent. -/
theorem actualStableOnePointCotangentPairing_pure (P : WP.PsiTheory) (d : Fin 1 → ℕ)
    (h : ∑ i, d i = WP.dimension 1 1) :
    complexStableOnePointOrbifoldPairing (∏ i, (actualStableOnePointCotangentClass i) ^ d i) =
      WP.pure P 1 (List.ofFn d) := by
  have h0 : d 0 = 1 := by
    simpa only [Fin.sum_univ_one, show WP.dimension 1 1 = 1 by decide] using h
  have hd : d = fun _ => 1 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi] using h0
  rw [hd]
  calc
    _ = 1 / 24 := actualStableOnePointCotangentPairing_baseOne
    _ = _ := by simp [WP.pure, P.base₁]

end WP.AlgebraicGeometry.MarkedCurves
