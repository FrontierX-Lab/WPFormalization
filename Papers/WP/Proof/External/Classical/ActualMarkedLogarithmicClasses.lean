import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointPsiBase
import Papers.WP.Proof.External.Classical.ActualGenusOneLogarithmicSection
import Papers.WP.Proof.Local.GenuineCutModuli.ActualOneHoledCoordinateIntegral

/-!
# Real one-marked curvature and the two geometric initial pairings

The coarse-line square vanishing and degree-zero integral are calculated
in the actual real de Rham ring. The top value uses the marked stabilizer.
The logarithmic class remains the pushforward from a supplied family,
with explicit section and WP identities.
-/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing

open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
open WP.Geometry.ProjectiveRealCohomology WP.Geometry.ProjectiveCohomologyComputation
open WP.V5.GenuineChildCut.OneBoundary MeasureTheory
open scoped ENNReal

attribute [local instance] complexStableOnePointCohomologyCommRing

/-- The original real marked cotangent class has square zero. -/
theorem actualMarkedCotangent_sq_zero :
    markedShortCotangentClass ^ 2 = 0 := by
  let classMap := realProjectiveDGA.evenClassMap.toLinearMap
  let toTotal := realProjectiveDGA.evenToTotal.toLinearMap
  have hClass : classMap ((1 / 12 : ℝ) • realCurvatureCycle) =
      (1 / 12 : ℝ) • classMap realCurvatureCycle := by
    change realProjectiveDGA.evenClassMap ((1 / 12 : ℝ) • realCurvatureCycle) =
      (1 / 12 : ℝ) • realProjectiveDGA.evenClassMap realCurvatureCycle
    rw [Algebra.smul_def (1 / 12 : ℝ) realCurvatureCycle,
      Algebra.smul_def (1 / 12 : ℝ) (realProjectiveDGA.evenClassMap realCurvatureCycle),
      map_mul, AlgHom.commutes]
  have hTotal : toTotal ((1 / 12 : ℝ) • classMap realCurvatureCycle) =
      (1 / 12 : ℝ) • toTotal (classMap realCurvatureCycle) :=
    toTotal.map_smulₛₗ (1 / 12) (classMap realCurvatureCycle)
  have hsq : (realProjectiveDGA.evenToTotal realCurvatureClass) ^ 2 = 0 := by
    apply realProjectiveDualNumberEquiv.injective
    rw [map_pow, realProjectiveDualNumberEquiv_curvature, DualNumber.eps_pow_two, map_zero]
  change (toTotal (classMap ((1 / 12 : ℝ) • realCurvatureCycle))) ^ 2 = 0
  rw [hClass, hTotal, smul_pow]
  change _ • (realProjectiveDGA.evenToTotal realCurvatureClass) ^ 2 = 0
  rw [hsq, smul_zero]

/-- In the compact orbifold pairing the constant class pairs to zero. -/
theorem actualMarkedOrbifoldPairing_one : complexStableOnePointOrbifoldPairing 1 = 0 := by
  have h : realTotalPairing 1 = 0 := by
    rw [← realProjectiveDualNumberEquiv_integral, realProjectiveDualNumberEquiv_one]
    rfl
  rw [complexStableOnePointOrbifoldPairing, LinearMap.smul_apply, h, smul_zero]

/-- It is enough to identify the marked line and the integral on the actual
coarse cohomology. No kappa or WP data enter this initial value. -/
theorem geometricPsi_of_orbifold_pairing (D : ∀ g n, DMClasses.{0} g n)
    (e : (D 1 1).Carrier ≃ₐ[ℝ] RealProjectiveCohomology)
    (he : e ((D 1 1).psi 0) = markedShortCotangentClass)
    (hI : ∀ a, (D 1 1).integral a = complexStableOnePointOrbifoldPairing (e a)) :
    geometricPsi D 1 [1] = 1 / 24 := by
  rw [geometricPsi_torus, hI, he, complexStableOnePointCotangentPairing]

/-- Once the marked integral is fixed, comparison at every nonnegative length
is equivalent to a single unshifted kappa degree. -/
theorem oneHoled_coordinate_comparison_iff (C : DMClasses.{0} 1 1)
    (hψ : C.integral (C.psi 0) = 1 / 24) :
    (∀ L : Fin 1 → ℝ, 0 ≤ L 0 →
      (∫⁻ x in {x : Fin 1 → ℝ | ∀ j, 0 < x j},
        ENNReal.ofReal (originalOneHoledHalfGap (L 0) (x 0)) *
          ∏ j : Fin 1, ENNReal.ofReal (x j)).toReal =
        C.integral ((C.wpClass + ∑ i, (L i ^ 2 / 2) • C.psi i) ^ dimension 1 1) /
          (dimension 1 1).factorial) ↔ C.integral C.kappa₁ = 1 / 24 := by
  simp only [show dimension 1 1 = 1 from rfl, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one, Fin.sum_univ_one, C.wolpert, map_add, map_smul, smul_eq_mul, hψ]
  constructor
  · intro h
    have h0 := h (fun _ => 0) le_rfl
    rw [original_one_holed_positive_coordinate_moment 0 le_rfl] at h0
    apply mul_left_cancel₀ (show 2 * Real.pi ^ 2 ≠ 0 by positivity)
    linarith
  · intro hk L hL
    rw [original_one_holed_positive_coordinate_moment (L 0) hL, hk]
    ring

variable {A : Type*} [CommRing A] (pull : RealProjectiveCohomology →+* A)
    (S : A) (push : A →+ RealProjectiveCohomology)
    (hS : S ^ 2 = -(pull markedShortCotangentClass * S))
    (hp : ∀ a, push (pull a * S) = a)
    (ω : RealProjectiveCohomology)
    (hω : ω = (2 * Real.pi ^ 2) •
      genusOneLogarithmicClass markedShortCotangentClass pull S push)

include hS hp in
/-- The orbifold pairing of any combination of the logarithmic class and
the original marked cotangent class. -/
theorem actualMarkedLogarithmic_mixed (m : ℕ) (d : Fin 1 → ℕ) :
    complexStableOnePointOrbifoldPairing
      (genusOneLogarithmicClass markedShortCotangentClass pull S push ^ m *
        ∏ i, (actualStableOnePointCotangentClass i) ^ d i) =
      if m + ∑ i, d i = 1 then 1 / 24 else 0 := by
  rw [← complexStableOnePointCotangentPairing]
  exact genusOneLogarithmicPairing markedShortCotangentClass pull S push
    complexStableOnePointOrbifoldPairing actualMarkedOrbifoldPairing_one
    actualMarkedCotangent_sq_zero hS hp m d

/-- The one-point genus-one classes with the actual signed curvature pairing. -/
def actualMarkedLogarithmicClasses : DMClasses.{0} 1 1 :=
  genusOneSectionClasses markedShortCotangentClass pull S push
    complexStableOnePointOrbifoldPairing actualMarkedOrbifoldPairing_one
    actualMarkedCotangent_sq_zero hS hp ω hω

/-- The genus-one base follows from the actual marked automorphism-weighted integral. -/
theorem geometricPsi_of_actualTorus (D : ∀ g n, DMClasses.{0} g n)
    (htor : D 1 1 = actualMarkedLogarithmicClasses pull S push hS hp ω hω) :
    geometricPsi D 1 [1] = 1 / 24 := by
  rw [geometricPsi_torus, htor]
  exact complexStableOnePointCotangentPairing

/-- The shifted class on the actual trinion pairs to the degree of the point
for arbitrary physical lengths. -/
theorem actualTrinion_shifted_class (L : Fin 3 → ℝ) :
    let C := actualTrinionPointClasses
    C.integral ((C.wpClass + ∑ i, (L i ^ 2 / 2) • C.psi i) ^ dimension 0 3) /
      (dimension 0 3).factorial = 1 := by
  simp [dimension]

/-- Compute the cohomological side of the physical one-boundary comparison.
The identification of this quantity with WP mass remains separate. -/
theorem actualMarkedLogarithmic_shifted_class (L : Fin 1 → ℝ) :
    let C := actualMarkedLogarithmicClasses pull S push hS hp ω hω
    C.integral ((C.wpClass + ∑ i, (L i ^ 2 / 2) • C.psi i) ^ dimension 1 1) /
      (dimension 1 1).factorial = (4 * Real.pi ^ 2 + L 0 ^ 2) / 48 := by
  have hpair : complexStableOnePointOrbifoldPairing
      (ω + (L 0 ^ 2 / 2) • markedShortCotangentClass) =
      (4 * Real.pi ^ 2 + L 0 ^ 2) / 48 := by
    rw [hω, genusOneLogarithmicClass_eq_cotangent markedShortCotangentClass pull S push
      actualMarkedCotangent_sq_zero hS hp, map_add, map_smul, map_smul,
      complexStableOnePointCotangentPairing, smul_eq_mul, smul_eq_mul]
    ring
  simp only [show dimension 1 1 = 1 from rfl, pow_one, Nat.factorial_one,
    Nat.cast_one, div_one, Fin.sum_univ_one]
  exact hpair

/-- Match the physical length and twist integral, including the cusp, with the shifted
pairing. The passage from the moduli quotient to this coordinate integral is separate. -/
theorem actualOneHoled_coordinate_eq_marked_pairing (L : Fin 1 → ℝ) (hL : 0 ≤ L 0) :
    let C := actualMarkedLogarithmicClasses pull S push hS hp ω hω
    (∫⁻ x in {x : Fin 1 → ℝ | ∀ j, 0 < x j},
      ENNReal.ofReal (originalOneHoledHalfGap (L 0) (x 0)) *
        ∏ j : Fin 1, ENNReal.ofReal (x j)).toReal =
      C.integral ((C.wpClass + ∑ i, (L i ^ 2 / 2) • C.psi i) ^ dimension 1 1) /
        (dimension 1 1).factorial := by
  have h := actualMarkedLogarithmic_shifted_class pull S push hS hp ω hω L
  exact (original_one_holed_positive_coordinate_moment (L 0) hL).trans
    ((show Real.pi ^ 2 / 12 + L 0 ^ 2 / 48 = (4 * Real.pi ^ 2 + L 0 ^ 2) / 48 by ring).trans
      h.symm)

/-- On a family with the two indicated fibers both pure initial values and the
dimension-one torus projection are now proved. -/
def intersectionRealizationOfActualBases (D : ∀ g n, DMClasses.{0} g n) (P : PsiTheory)
    (htri : D 0 3 = actualTrinionPointClasses)
    (htor : D 1 1 = actualMarkedLogarithmicClasses pull S push hS hp ω hω)
    (hdvv : GeometricTopDVV D) (hk₀ : (D 0 4).kappa₁ = (D 0 4).psi 0)
    (hh : HigherKappaProjection D) :
    IntersectionRealization.{0} P :=
  intersectionRealizationOfGenusOneSection markedShortCotangentClass pull S push
    complexStableOnePointOrbifoldPairing actualMarkedOrbifoldPairing_one
    actualMarkedCotangent_sq_zero hS hp ω hω D P htri htor
    complexStableOnePointCotangentPairing hdvv hk₀ hh

end WP.External.TopPairing
