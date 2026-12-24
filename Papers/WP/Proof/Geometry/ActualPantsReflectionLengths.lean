module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Prescribed lengths for three pairs of disjoint semicircle mirrors. -/

@[expose] public section

open Matrix
open scoped Matrix MatrixGroups

namespace WP.V5.Local.BorderedSource

/-- The determinant-one product of the two real semicircle reflections, using
the unit-determinant-absolute-value representative for each reflection. -/
noncomputable def semicircleReflectionPair (a b R S : ℝ) (hR : R ≠ 0) (hS : S ≠ 0) :
    SL(2, ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    R⁻¹ • !![a, R ^ 2 - a ^ 2; 1, -a]
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    S⁻¹ • !![b, S ^ 2 - b ^ 2; 1, -b]
  refine ⟨A * B, ?_⟩
  have hA : A.det = -1 := by
    simp [A, Matrix.det_fin_two]
    field_simp
    ring
  have hB : B.det = -1 := by
    simp [B, Matrix.det_fin_two]
    field_simp
    ring
  rw [Matrix.det_mul, hA, hB]
  norm_num

theorem semicircleReflectionPair_trace (a b R S : ℝ) (hR : R ≠ 0) (hS : S ≠ 0) :
    Matrix.trace (semicircleReflectionPair a b R S hR hS).val =
      (R ^ 2 + S ^ 2 - (a - b) ^ 2) / (R * S) := by
  simp [semicircleReflectionPair, Matrix.trace, Fin.sum_univ_two]
  field_simp
  ring

/-- Inner radius of the normalized concentric pants mirrors. -/
noncomputable def prescribedPantsInnerRadius (ell₀ : ℝ) : ℝ := Real.exp (-ell₀ / 4)

/-- Outer radius of the normalized concentric pants mirrors. -/
noncomputable def prescribedPantsOuterRadius (ell₀ : ℝ) : ℝ := Real.exp (ell₀ / 4)

/-- Radius of the third mirror at the prescribed three physical periods. -/
noncomputable def prescribedPantsThirdRadius (ell₀ ell₁ ell₂ : ℝ) : ℝ :=
  let R₀ := prescribedPantsInnerRadius ell₀
  let R₁ := prescribedPantsOuterRadius ell₀
  (R₁ ^ 2 - R₀ ^ 2) / (2 * (R₀ * Real.cosh (ell₁ / 2) + R₁ * Real.cosh (ell₂ / 2)))

/-- Positive center of the third mirror in the same fixed semicircle model. -/
noncomputable def prescribedPantsThirdCenter (ell₀ ell₁ ell₂ : ℝ) : ℝ :=
  let R₀ := prescribedPantsInnerRadius ell₀
  let r := prescribedPantsThirdRadius ell₀ ell₁ ell₂
  Real.sqrt (r ^ 2 + R₀ ^ 2 + 2 * r * R₀ * Real.cosh (ell₁ / 2))

/-- The fixed explicit parameters realize the exact three physical periods. -/
theorem prescribed_semicircle_reflection_pants_lengths (ell₀ ell₁ ell₂ : ℝ)
    (h₀ : 0 < ell₀) (h₁ : 0 ≤ ell₁) (h₂ : 0 ≤ ell₂) :
    let R₀ := prescribedPantsInnerRadius ell₀
    let R₁ := prescribedPantsOuterRadius ell₀
    let r := prescribedPantsThirdRadius ell₀ ell₁ ell₂
    let x := prescribedPantsThirdCenter ell₀ ell₁ ell₂
    ∃ hR₀ : 0 < R₀, ∃ hR₁ : 0 < R₁, ∃ hr : 0 < r,
      R₀ < R₁ ∧ R₀ + r ≤ x ∧ x + r ≤ R₁ ∧
      (x = R₀ + r ↔ ell₁ = 0) ∧ (x + r = R₁ ↔ ell₂ = 0) ∧
      |Matrix.trace (semicircleReflectionPair 0 0 R₀ R₁ hR₀.ne' hR₁.ne').val| =
        2 * Real.cosh (ell₀ / 2) ∧
      |Matrix.trace (semicircleReflectionPair 0 x R₀ r hR₀.ne' hr.ne').val| =
        2 * Real.cosh (ell₁ / 2) ∧
      |Matrix.trace (semicircleReflectionPair x 0 r R₁ hr.ne' hR₁.ne').val| =
        2 * Real.cosh (ell₂ / 2) := by
  let R₀ := Real.exp (-ell₀ / 4)
  let R₁ := Real.exp (ell₀ / 4)
  let c₁ := Real.cosh (ell₁ / 2)
  let c₂ := Real.cosh (ell₂ / 2)
  let d := 2 * (R₀ * c₁ + R₁ * c₂)
  let r := (R₁ ^ 2 - R₀ ^ 2) / d
  let x := Real.sqrt (r ^ 2 + R₀ ^ 2 + 2 * r * R₀ * c₁)
  have hR₀ : 0 < R₀ := Real.exp_pos _
  have hR₁ : 0 < R₁ := Real.exp_pos _
  have hRing : R₀ < R₁ := Real.exp_lt_exp.mpr (by linarith)
  have hc₁ : 1 ≤ c₁ := Real.one_le_cosh _
  have hc₂ : 1 ≤ c₂ := Real.one_le_cosh _
  have hD : 0 < d := by
    dsimp [d]
    positivity
  have hDiff : 0 < R₁ ^ 2 - R₀ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hRing) (add_pos hR₀ hR₁)]
  have hr : 0 < r := div_pos hDiff hD
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hDLower : 2 * (R₀ + R₁) ≤ d := by
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_left hc₁ hR₀.le,
      mul_le_mul_of_nonneg_left hc₂ hR₁.le]
  have hrBound : 2 * r ≤ R₁ - R₀ := by
    have hRhs := mul_le_mul_of_nonneg_left hDLower (sub_nonneg.mpr hRing.le)
    dsimp [r]
    rw [← mul_div_assoc, div_le_iff₀ hD]
    nlinarith
  have hOuterPositive : 0 < R₁ - r := by linarith
  have hSplit : 2 * r * R₀ * c₁ + 2 * r * R₁ * c₂ = R₁ ^ 2 - R₀ ^ 2 := by
    have h := (div_mul_cancel₀ (R₁ ^ 2 - R₀ ^ 2) hD.ne' : r * d = _)
    dsimp [d] at h
    linear_combination h
  have hxSq : x ^ 2 = r ^ 2 + R₀ ^ 2 + 2 * r * R₀ * c₁ := by
    apply Real.sq_sqrt
    positivity
  have hxSqOuter : x ^ 2 = r ^ 2 + R₁ ^ 2 - 2 * r * R₁ * c₂ := by
    linarith only [hxSq, hSplit]
  have hxInner : R₀ + r ≤ x := by
    have hmul := mul_nonneg (mul_nonneg hr.le hR₀.le) (sub_nonneg.mpr hc₁)
    nlinarith [sq_nonneg (x - (R₀ + r))]
  have hxOuter : x + r ≤ R₁ := by
    have hmul := mul_nonneg (mul_nonneg hr.le hR₁.le) (sub_nonneg.mpr hc₂)
    have hs : x ^ 2 ≤ (R₁ - r) ^ 2 := by nlinarith only [hxSqOuter, hmul]
    have hle : x ≤ R₁ - r := (sq_le_sq₀ hx hOuterPositive.le).mp hs
    linarith
  have hCoshZero (ell : ℝ) (he : 0 ≤ ell) :
      Real.cosh (ell / 2) = 1 ↔ ell = 0 := by
    constructor
    · intro h
      have h' := congrArg Real.arcosh h
      rw [Real.arcosh_cosh (by linarith : 0 ≤ ell / 2),
        (Real.arcosh_eq_zero_iff le_rfl).mpr rfl] at h'
      linarith
    · rintro rfl
      simp
  have hxInnerZero : x = R₀ + r ↔ ell₁ = 0 := by
    rw [← hCoshZero ell₁ h₁]
    change x = R₀ + r ↔ c₁ = 1
    constructor
    · intro he
      rw [he] at hxSq
      have hp : 2 * r * R₀ ≠ 0 := by positivity
      apply (mul_right_inj' hp).mp
      nlinarith only [hxSq]
    · intro he
      rw [he] at hxSq
      have hs : x ^ 2 = (R₀ + r) ^ 2 := by nlinarith only [hxSq]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (by linarith)
  have hxOuterZero : x + r = R₁ ↔ ell₂ = 0 := by
    rw [← hCoshZero ell₂ h₂]
    change x + r = R₁ ↔ c₂ = 1
    constructor
    · intro he
      have he' : x = R₁ - r := by linarith
      rw [he'] at hxSqOuter
      have hp : 2 * r * R₁ ≠ 0 := by positivity
      apply (mul_right_inj' hp).mp
      nlinarith only [hxSqOuter]
    · intro he
      rw [he] at hxSqOuter
      have hs : x ^ 2 = (R₁ - r) ^ 2 := by nlinarith only [hxSqOuter]
      have he' : x = R₁ - r :=
        (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (by linarith)
      linarith
  refine ⟨hR₀, hR₁, hr, hRing, hxInner, hxOuter, hxInnerZero,
    hxOuterZero, ?_, ?_, ?_⟩
  · rw [semicircleReflectionPair_trace]
    have hTrace : (R₀ ^ 2 + R₁ ^ 2 - (0 - 0) ^ 2) / (R₀ * R₁) =
        2 * Real.cosh (ell₀ / 2) := by
      have hm : R₀ * R₁ = 1 := by
        dsimp [R₀, R₁]
        rw [← Real.exp_add, show -ell₀ / 4 + ell₀ / 4 = 0 by ring, Real.exp_zero]
      have hA : R₀ ^ 2 = Real.exp (-(ell₀ / 2)) := by
        dsimp [R₀]
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      have hB : R₁ ^ 2 = Real.exp (ell₀ / 2) := by
        dsimp [R₁]
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      rw [hA, hB, hm, Real.cosh_eq]
      ring
    change |(R₀ ^ 2 + R₁ ^ 2 - (0 - 0) ^ 2) / (R₀ * R₁)| = _
    rw [hTrace, abs_of_nonneg (by positivity)]
  · rw [semicircleReflectionPair_trace]
    have hTrace : (R₀ ^ 2 + r ^ 2 - (0 - x) ^ 2) / (R₀ * r) = -(2 * c₁) := by
      apply (div_eq_iff (mul_pos hR₀ hr).ne').mpr
      nlinarith only [hxSq]
    change |(R₀ ^ 2 + r ^ 2 - (0 - x) ^ 2) / (R₀ * r)| = _
    rw [hTrace, abs_neg, abs_of_nonneg (by linarith)]
  · rw [semicircleReflectionPair_trace]
    have hTrace : (r ^ 2 + R₁ ^ 2 - (x - 0) ^ 2) / (r * R₁) = 2 * c₂ := by
      apply (div_eq_iff (mul_pos hr hR₁).ne').mpr
      nlinarith only [hxSqOuter]
    change |(r ^ 2 + R₁ ^ 2 - (x - 0) ^ 2) / (r * R₁)| = _
    rw [hTrace, abs_of_nonneg (by linarith)]

/-- For any prescribed three nonnegative boundary lengths with the first
positive, a concentric pair and a third semicircle have disjoint deleted
half-planes. The adjacent Euclidean endpoints agree exactly at zero lengths,
and the products of actual reflection matrices have the corresponding
absolute traces. -/
theorem exists_semicircle_reflection_pants_lengths (ell₀ ell₁ ell₂ : ℝ)
    (h₀ : 0 < ell₀) (h₁ : 0 ≤ ell₁) (h₂ : 0 ≤ ell₂) :
    ∃ R₀ R₁ r x : ℝ, ∃ hR₀ : 0 < R₀, ∃ hR₁ : 0 < R₁, ∃ hr : 0 < r,
      R₀ < R₁ ∧ R₀ + r ≤ x ∧ x + r ≤ R₁ ∧
      (x = R₀ + r ↔ ell₁ = 0) ∧ (x + r = R₁ ↔ ell₂ = 0) ∧
      |Matrix.trace (semicircleReflectionPair 0 0 R₀ R₁ hR₀.ne' hR₁.ne').val| =
        2 * Real.cosh (ell₀ / 2) ∧
      |Matrix.trace (semicircleReflectionPair 0 x R₀ r hR₀.ne' hr.ne').val| =
        2 * Real.cosh (ell₁ / 2) ∧
      |Matrix.trace (semicircleReflectionPair x 0 r R₁ hr.ne' hR₁.ne').val| =
        2 * Real.cosh (ell₂ / 2) := by
  exact ⟨_, _, _, _, prescribed_semicircle_reflection_pants_lengths ell₀ ell₁ ell₂ h₀ h₁ h₂⟩

end WP.V5.Local.BorderedSource
