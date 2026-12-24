import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Tactic.Ring

/-! Actual degree-four and degree-six coefficients lifted from a residue field. -/

noncomputable section
set_option autoImplicit false

open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem shortCubicCoefficients_clearFractions (B K : Type)
    [CommRing B] [IsDomain B] [Field K]
    [Algebra B K] [IsFractionRing B K] (a b : K) :
    ∃ (A B' : B) (u : Kˣ),
      (u : K) ^ 4 * a = algebraMap B K A ∧ (u : K) ^ 6 * b = algebraMap B K B' := by
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj B⁰ a
  obtain ⟨⟨y, t⟩, ht⟩ := IsLocalization.surj B⁰ b
  let d : B⁰ := s * t
  let φ := algebraMap B K
  let u := (IsLocalization.map_units K d).unit
  have hu : (u : K) = φ d := IsUnit.unit_spec _
  have hd : φ (d : B) = φ (s : B) * φ (t : B) := map_mul φ _ _
  refine ⟨x * (t : B) * (d : B) ^ 3, y * (s : B) * (d : B) ^ 5, u, ?_, ?_⟩
  · calc
      (u : K) ^ 4 * a = φ (d : B) ^ 3 * (a * φ (s : B)) * φ (t : B) := by
        rw [hu, pow_succ, hd]
        ring
      _ = φ (x * (t : B) * (d : B) ^ 3) := by
        rw [hs, map_mul, map_mul, map_pow]
        ring
  · calc
      (u : K) ^ 6 * b = φ (d : B) ^ 5 * (b * φ (t : B)) * φ (s : B) := by
        rw [hu, pow_succ, hd]
        ring
      _ = φ (y * (s : B) * (d : B) ^ 5) := by
        rw [ht, map_mul, map_mul, map_pow]
        ring

/-- The original two punctured coefficients over the ideal residue field can both be obtained
from the original base after one actual weighted rescaling. -/
theorem exists_actualShortCubicResidueCoefficientLift {R : Type} [CommRing R]
    (I : Ideal R) [I.IsPrime] (a b : I.ResidueField) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ (A B : R) (u : I.ResidueFieldˣ),
      let φ := (algebraMap (R ⧸ I) I.ResidueField).comp (Ideal.Quotient.mk I)
      (u : I.ResidueField) ^ 4 * a = φ A ∧ (u : I.ResidueField) ^ 6 * b = φ B ∧
        (φ A ≠ 0 ∨ φ B ≠ 0) := by
  obtain ⟨A, B, u, hA, hB⟩ := shortCubicCoefficients_clearFractions (R ⧸ I) I.ResidueField a b
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective A
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective B
  refine ⟨a₀, b₀, u, hA, hB, h.imp ?_ ?_⟩
  · intro ha
    change algebraMap (R ⧸ I) I.ResidueField (Ideal.Quotient.mk I a₀) ≠ 0
    rw [← hA]
    exact mul_ne_zero (pow_ne_zero _ u.ne_zero) ha
  · intro hb
    change algebraMap (R ⧸ I) I.ResidueField (Ideal.Quotient.mk I b₀) ≠ 0
    rw [← hB]
    exact mul_ne_zero (pow_ne_zero _ u.ne_zero) hb

end WP.AlgebraicGeometry.MarkedCurves
