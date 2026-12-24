import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination

/-! The pointed short Weierstrass chart and its discriminant boundary. -/

set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassCurve

/-- The short Weierstrass equation with its usual point at infinity. -/
def actualShortWeierstrass {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, A, B⟩

/-- The admissible change inducing weights four and six on the short coefficients. -/
def actualShortWeierstrassRescaling {R : Type*} [CommRing R] (u : Rˣ) : VariableChange R :=
  ⟨u⁻¹, 0, 0, 0⟩

theorem actualShortWeierstrassRescaling_eq {R : Type*} [CommRing R] (u : Rˣ) (A B : R) :
    actualShortWeierstrassRescaling u • actualShortWeierstrass A B =
      actualShortWeierstrass ((u : R) ^ 4 * A) ((u : R) ^ 6 * B) := by
  ext <;> simp [actualShortWeierstrass, actualShortWeierstrassRescaling, variableChange_def]

theorem actualShortWeierstrass_discriminant {R : Type*} [CommRing R] (A B : R) :
    (actualShortWeierstrass A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp only [actualShortWeierstrass, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem actualShortWeierstrassRescaling_discriminant {R : Type*} [CommRing R]
    (u : Rˣ) (A B : R) :
    (actualShortWeierstrassRescaling u • actualShortWeierstrass A B).Δ =
      (u : R) ^ 12 * (actualShortWeierstrass A B).Δ := by
  simpa only [actualShortWeierstrassRescaling, inv_inv] using
    variableChange_Δ (actualShortWeierstrass A B) (actualShortWeierstrassRescaling u)

section Field

variable {K : Type*} [Field K] [CharZero K]

private theorem short_change_has_zero_translations {A B A' B' : K}
    (C : VariableChange K)
    (h : C • actualShortWeierstrass A B = actualShortWeierstrass A' B') :
    C.r = 0 ∧ C.s = 0 ∧ C.t = 0 := by
  have hu : (↑C.u⁻¹ : K) ≠ 0 := Units.ne_zero _
  have hs : (↑C.u⁻¹ : K) * (2 * C.s) = 0 := by
    simpa [variableChange_a₁, actualShortWeierstrass] using congrArg WeierstrassCurve.a₁ h
  have hs₀ : C.s = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hu)).resolve_left (by norm_num)
  have hr : (↑C.u⁻¹ : K) ^ 2 * (3 * C.r) = 0 := by
    simpa [variableChange_a₂, actualShortWeierstrass, hs₀] using congrArg WeierstrassCurve.a₂ h
  have hr₀ : C.r = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (pow_ne_zero 2 hu))).resolve_left
      (by norm_num)
  have ht : (↑C.u⁻¹ : K) ^ 3 * (2 * C.t) = 0 := by
    simpa [variableChange_a₃, actualShortWeierstrass, hr₀] using congrArg WeierstrassCurve.a₃ h
  have ht₀ : C.t = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero 3 hu))).resolve_left
      (by norm_num)
  exact ⟨hr₀, hs₀, ht₀⟩

/-- With two nonzero coefficients, the actual pointed Weierstrass
stabilizer is exactly the two admissible sign changes. -/
theorem actualShortWeierstrass_stabilizer {A B : K} (hA : A ≠ 0) (hB : B ≠ 0)
    (C : VariableChange K) :
    C • actualShortWeierstrass A B = actualShortWeierstrass A B ↔
      C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧ (↑C.u⁻¹ : K) ^ 2 = 1 := by
  let u : Kˣ := C.u⁻¹
  have hChange : C.r = 0 → C.s = 0 → C.t = 0 → C = actualShortWeierstrassRescaling u := by
    intro hr hs ht
    ext <;> simp [actualShortWeierstrassRescaling, u, hr, hs, ht]
  constructor
  · intro h
    obtain ⟨hr, hs, ht⟩ := short_change_has_zero_translations C h
    rw [hChange hr hs ht, actualShortWeierstrassRescaling_eq] at h
    have ha := congrArg WeierstrassCurve.a₄ h
    have hb := congrArg WeierstrassCurve.a₆ h
    change (u : K) ^ 4 * A = A at ha
    change (u : K) ^ 6 * B = B at hb
    have h4 : (u : K) ^ 4 = 1 := mul_right_cancel₀ hA (ha.trans (one_mul A).symm)
    have h6 : (u : K) ^ 6 = 1 := mul_right_cancel₀ hB (hb.trans (one_mul B).symm)
    refine ⟨hr, hs, ht, ?_⟩
    change (u : K) ^ 2 = 1
    calc
      (u : K) ^ 2 = (u : K) ^ 4 * (u : K) ^ 2 := by rw [h4, one_mul]
      _ = (u : K) ^ 6 := (pow_add (u : K) 4 2).symm
      _ = 1 := h6
  · rintro ⟨hr, hs, ht, h2⟩
    change (u : K) ^ 2 = 1 at h2
    have h4 : (u : K) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, h2, one_mul]
    have h6 : (u : K) ^ 6 = 1 := by
      rw [show (6 : ℕ) = 4 + 2 by decide, pow_add, h4, h2, one_mul]
    rw [hChange hr hs ht, actualShortWeierstrassRescaling_eq]
    simp only [h4, h6, one_mul]

private theorem short_boundary_parameter {A B : K}
    (hΔ : (actualShortWeierstrass A B).Δ = 0) (hPair : A ≠ 0 ∨ B ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ A = -3 * t ^ 2 ∧ B = 2 * t ^ 3 := by
  rw [actualShortWeierstrass_discriminant] at hΔ
  have h : (4 : K) * A ^ 3 + 27 * B ^ 2 = 0 :=
    (mul_eq_zero.mp hΔ).resolve_left (by norm_num)
  have hA : A ≠ 0 := by
    intro hA₀
    rw [hA₀] at h
    have hB₂ : B ^ 2 = 0 :=
      (mul_eq_zero.mp (by simpa using h : (27 : K) * B ^ 2 = 0)).resolve_left (by norm_num)
    exact hPair.elim (fun hA' => hA' hA₀) (fun hB' => hB' (eq_zero_of_pow_eq_zero hB₂))
  have hDenom : 2 * A ≠ 0 := mul_ne_zero (by norm_num) hA
  let t := -3 * B / (2 * A)
  have h2 : t ^ 2 = -A / 3 := by
    dsimp only [t]
    rw [div_pow]
    apply (div_eq_div_iff (pow_ne_zero 2 hDenom) (by norm_num)).2
    linear_combination h
  have h3 : t ^ 3 = B / 2 := by
    calc
      t ^ 3 = t * t ^ 2 := by ring
      _ = (-3 * B / (2 * A)) * (-A / 3) := congrArg (fun z : K => t * z) h2
      _ = B / 2 := by
        rw [div_mul_div_comm]
        apply (div_eq_div_iff (mul_ne_zero hDenom (by norm_num)) (by norm_num)).2
        ring
  have hA' : A = -3 * t ^ 2 := by rw [h2]; ring
  have hB' : B = 2 * t ^ 3 := by rw [h3]; ring
  exact ⟨t, fun ht => hA (by simpa [ht] using hA'), hA', hB'⟩

/-- Over an algebraically closed field, the nonzero discriminant-zero
locus is one orbit of the actual pointed coordinate changes. -/
theorem actualShortWeierstrass_boundary_orbit [IsAlgClosed K] {A B : K}
    (hΔ : (actualShortWeierstrass A B).Δ = 0) (hPair : A ≠ 0 ∨ B ≠ 0) :
    ∃ u : Kˣ, actualShortWeierstrassRescaling u • actualShortWeierstrass (-3 : K) 2 =
      actualShortWeierstrass A B := by
  obtain ⟨t, ht, hA, hB⟩ := short_boundary_parameter hΔ hPair
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 2) (by decide)
  have hv₀ : v ≠ 0 := fun h => ht (by simpa [h] using hv.symm)
  refine ⟨Units.mk0 v hv₀, ?_⟩
  have h4 : v ^ 4 = t ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hv]
  have h6 : v ^ 6 = t ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hv]
  rw [actualShortWeierstrassRescaling_eq]
  change actualShortWeierstrass (v ^ 4 * (-3)) (v ^ 6 * 2) = actualShortWeierstrass A B
  rw [h4, h6, mul_comm (t ^ 2), mul_comm (t ^ 3), ← hA, ← hB]

end Field

section FieldEquations

variable {K : Type*} [Field K]

/-- The centered local equation of the boundary cubic at its singular point. -/
theorem actualShortWeierstrass_boundary_localEquation (x y : K) :
    (actualShortWeierstrass (-3 : K) 2).toAffine.Equation (1 + x) y ↔
      y ^ 2 = x ^ 2 * (3 + x) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [actualShortWeierstrass, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

/-- The affine point `(1,0)` belongs to the boundary curve and is singular. -/
theorem actualShortWeierstrass_boundary_singular :
    (actualShortWeierstrass (-3 : K) 2).toAffine.Equation 1 0 ∧
      ¬ (actualShortWeierstrass (-3 : K) 2).toAffine.Nonsingular 1 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  norm_num [actualShortWeierstrass]

/-- On the coefficient slice through the boundary cubic, the discriminant
has a simple zero with the displayed nonzero linear term. -/
theorem actualShortWeierstrass_boundary_transverseDiscriminant (t : K) :
    (actualShortWeierstrass (-3 : K) (2 + t)).Δ = -432 * t * (t + 4) := by
  rw [actualShortWeierstrass_discriminant]
  ring

end FieldEquations

end WP.AlgebraicGeometry.MarkedCurves
