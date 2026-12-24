import Papers.WP.Proof.External.Classical.ActualLowDegreeKappaProjection

/-!
# The logarithmic class of a one-point genus-one family

For a family with dualizing class pulled back from the marked cotangent,
the square of the logarithmic class consists of one copy of the section
times the cotangent class. The proof uses the section self-intersection
and its degree-one pushforward. The resulting top pairing is the original
orbifold pairing and the WP class equality is retained as an input.
-/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing

section GenusOneSection

variable {B : Type} [CommRing B]
    {A : Type*} [CommRing A] (ψ : B) (pull : B →+* A) (S : A) (push : A →+ B)

/-- The pushforward of the square of the relative logarithmic class. -/
def genusOneLogarithmicClass : B := push ((pull ψ + S) ^ 2)

/-- The two section terms and the self-intersection leave one marked cotangent. -/
theorem genusOneLogarithmicClass_eq_cotangent (hψ : ψ ^ 2 = 0)
    (hS : S ^ 2 = -(pull ψ * S)) (hp : ∀ a, push (pull a * S) = a) :
    genusOneLogarithmicClass ψ pull S push = ψ := by
  have hz : (pull ψ) ^ 2 = 0 := by rw [← map_pow, hψ, map_zero]
  have he : (pull ψ + S) ^ 2 = pull ψ * S := by
    linear_combination hz + hS
  rw [genusOneLogarithmicClass, he, hp]

variable [Algebra ℝ B]

/-- All exponents are covered, including the wrong-degree convention. -/
theorem genusOneLogarithmicPairing (I : B →ₗ[ℝ] ℝ) (hI : I 1 = 0) (hψ : ψ ^ 2 = 0)
    (hS : S ^ 2 = -(pull ψ * S)) (hp : ∀ a, push (pull a * S) = a)
    (m : ℕ) (d : Fin 1 → ℕ) :
    I (genusOneLogarithmicClass ψ pull S push ^ m * ∏ i, ψ ^ d i) =
      if m + ∑ i, d i = 1 then I ψ else 0 := by
  rw [genusOneLogarithmicClass_eq_cotangent ψ pull S push hψ hS hp,
    Finset.prod_pow_eq_pow_sum, ← pow_add]
  generalize m + ∑ i, d i = k
  by_cases h : k = 1
  · rw [ite_eq_left h, h, pow_one]
  · rw [ite_eq_right h]
    by_cases hz : k = 0
    · rw [hz, pow_zero, hI]
    · rw [pow_eq_zero_of_le (by omega : 2 ≤ k) hψ, map_zero]

/-- One fixed type with the supplied class representatives and actual top pairing.
There is no construction of a universal curve or a WP comparison in this definition. -/
def genusOneSectionClasses (I : B →ₗ[ℝ] ℝ) (hI : I 1 = 0) (hψ : ψ ^ 2 = 0)
    (hS : S ^ 2 = -(pull ψ * S)) (hp : ∀ a, push (pull a * S) = a)
    (ω : B) (hω : ω = (2 * Real.pi ^ 2) • genusOneLogarithmicClass ψ pull S push) :
    DMClasses.{0} 1 1 where
  Carrier := B
  psi _ := ψ
  kappa₁ := genusOneLogarithmicClass ψ pull S push
  wpClass := ω
  integral := I
  wolpert := hω
  dimension_vanish m d h := by
    have hn : m + ∑ i, d i ≠ 1 := h
    exact (genusOneLogarithmicPairing ψ pull S push I hI hψ hS hp m d).trans
      (ite_eq_right hn)

/-- No independent kappa identification or mixed-transform hypothesis at the torus
is needed when the relative dualizing and section classes have these maps. -/
def intersectionRealizationOfGenusOneSection (I : B →ₗ[ℝ] ℝ) (hI : I 1 = 0)
    (hψ : ψ ^ 2 = 0) (hS : S ^ 2 = -(pull ψ * S)) (hp : ∀ a, push (pull a * S) = a)
    (ω : B) (hω : ω = (2 * Real.pi ^ 2) • genusOneLogarithmicClass ψ pull S push)
    (D : ∀ g n, DMClasses.{0} g n) (P : PsiTheory)
    (htri : D 0 3 = WP.AlgebraicGeometry.actualTrinionPointClasses)
    (htor : D 1 1 = genusOneSectionClasses ψ pull S push I hI hψ hS hp ω hω)
    (hdegree : I ψ = 1 / 24) (hdvv : GeometricTopDVV D)
    (hk₀ : (D 0 4).kappa₁ = (D 0 4).psi 0) (hh : HigherKappaProjection D) :
    IntersectionRealization.{0} P := by
  refine intersectionRealizationOfActualTrinion D P htri ?_ hdvv hk₀ ?_ hh
  · rw [htor]
    exact hdegree
  · rw [htor]
    exact genusOneLogarithmicClass_eq_cotangent ψ pull S push hψ hS hp

end GenusOneSection

end WP.External.TopPairing
