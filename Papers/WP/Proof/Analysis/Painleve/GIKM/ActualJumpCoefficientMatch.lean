import Papers.WP.Proof.Analysis.Painleve.GIKM.PairJumpRecurrence
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedLaplaceLeading
import Papers.WP.Proof.HigherOrder.ComplexAsymptoticUniqueness

/-! The actual joint radical pair supplies a normalized local form with
canonical coefficients, then uniqueness identifies the original actual alpha. -/
noncomputable section
namespace WP.Analysis.PainleveOrderedJumpActual
open Set Filter Complex Metric MeasureTheory
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel WP.Analysis.PainleveCCHActual WP.HigherOrder
open scoped Topology

def jointRadicalAlpha (ρ : ℝ) (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  jointRadicalCoefficient ρ A (1 - z) / jointRadicalCoefficient ρ A 0

lemma jointRadicalCoefficient_zero (ρ : ℝ) (A : ℂ → ℂ) :
    jointRadicalCoefficient ρ A 0 = -A 0 / (2 * (Real.sqrt ρ : ℂ)) := by
  dsimp [jointRadicalCoefficient]
  ring

lemma jointRadicalCoefficient_coeff (ρ : ℝ) {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) (n : ℕ) :
    WP.coeff (jointRadicalCoefficient ρ A) n =
      -((n : ℂ) + 1 / 2) * WP.coeff A n / (Real.sqrt ρ : ℂ) := by
  have he : jointRadicalCoefficient ρ A = fun z =>
      -(Real.sqrt ρ : ℂ)⁻¹ * ((1 / 2 : ℂ) * A z + z * deriv A z) := by
    funext z
    dsimp [jointRadicalCoefficient]
    ring
  rw [he, pair_coeff_const_mul,
    pair_coeff_add (f := fun z => (1 / 2 : ℂ) * A z) (g := fun z => z * deriv A z)
      (analyticAt_const.mul hA) (analyticAt_id.mul hA.deriv),
    pair_coeff_const_mul, pair_coeff_id_deriv hA]
  ring

lemma pair_coeff_comp_neg (f : ℂ → ℂ) (n : ℕ) :
    WP.coeff (fun z => f (-z)) n = (-1 : ℂ) ^ n * WP.coeff f n := by
  unfold WP.coeff
  rw [iteratedDeriv_comp_neg]
  simp only [neg_zero, smul_eq_mul]
  ring

lemma jointRadicalAlpha_coeff (ρ : ℝ) {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) (n : ℕ) :
    WP.coeff (fun z => jointRadicalAlpha ρ A (1 + z)) n =
      (jointRadicalCoefficient ρ A 0)⁻¹ * (-1 : ℂ) ^ n *
        (-((n : ℂ) + 1 / 2) * WP.coeff A n / (Real.sqrt ρ : ℂ)) := by
  have he : (fun z => jointRadicalAlpha ρ A (1 + z)) = fun z =>
      (jointRadicalCoefficient ρ A 0)⁻¹ * jointRadicalCoefficient ρ A (-z) := by
    funext z
    unfold jointRadicalAlpha
    rw [show (1 : ℂ) - (1 + z) = -z by ring]
    ring
  rw [he, pair_coeff_const_mul, pair_coeff_comp_neg, jointRadicalCoefficient_coeff ρ hA]
  ring

lemma halfGamma_from_lower (n : ℕ) :
    halfGamma n = ((n : ℂ) + 1 / 2) * (Real.Gamma ((1 / 2 : ℝ) + (n : ℝ)) : ℂ) := by
  have hn : (n : ℂ) + 1 / 2 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := Complex.Gamma_add_one ((n : ℂ) + 1 / 2) hn
  rw [show (n : ℂ) + 1 / 2 + 1 = (n : ℂ) + 3 / 2 by ring] at h
  have he : (n : ℂ) + 1 / 2 = (((1 / 2 : ℝ) + (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.Gamma_ofReal] at h
  simpa only [halfGamma, ← he] using h

lemma jointRadicalAlpha_gamma_ratio {ρ : ℝ} (hρ : 0 < ρ) {A : ℂ → ℂ}
    (hA : AnalyticAt ℂ A 0) (hA0 : A 0 ≠ 0) (n : ℕ) :
    (Real.Gamma ((1 / 2 : ℝ) + (n : ℝ)) : ℂ) *
      WP.coeff (fun z => jointRadicalAlpha ρ A (1 + z)) n =
      (Real.sqrt Real.pi : ℂ) * pairGammaCoefficient A n / (halfGamma 0 * A 0) := by
  have hroot : (Real.sqrt ρ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [jointRadicalAlpha_coeff ρ hA, jointRadicalCoefficient_zero,
    pairGammaCoefficient, halfGamma_from_lower n, halfGamma_zero]
  field_simp

lemma jointRadicalAlpha_gamma_coeff {ρ : ℝ} (hρ : 0 < ρ) (hρq : ρ < 1 / 4)
    {A : ℂ → ℂ} (hA : AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ)) (hA0 : A 0 ≠ 0)
    (hAd : ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt A (pairAInput nativeBorelPairKernel A z) z)
    (n : ℕ) :
    (Real.Gamma ((1 / 2 : ℝ) + (n : ℝ)) : ℂ) *
      WP.coeff (fun z => jointRadicalAlpha ρ A (1 + z)) n =
        (Real.sqrt Real.pi : ℂ) * (jumpCoefficient n : ℂ) := by
  rw [jointRadicalAlpha_gamma_ratio hρ (hA 0 (mem_ball_self hρ)) hA0,
    actual_pairGamma_eq_jumpCoefficient hρ hρq hA hAd]
  field_simp [halfGamma_ne_zero, hA0]

/-- This same actual H0 has jointly produced local data whose all-order
normalized coefficients have been proved to be the canonical jump table. -/
theorem exists_sameH_canonical_local_coefficients :
    ∃ D : CCHData, D.H₀ = slitBorelH ∧ D.S ≠ 0 ∧ ∀ n : ℕ,
      (Real.Gamma ((1 / 2 : ℝ) + (n : ℝ)) : ℂ) *
        WP.coeff (fun z => D.α (1 + z)) n = (Real.sqrt Real.pi : ℂ) * (jumpCoefficient n : ℂ) := by
  obtain ⟨ρ, hρ, hρq, A, β, hA, hβ, hA0, hAd, he⟩ := exists_nativeBorel_joint_local
  let C := jointRadicalCoefficient ρ A
  let r := ρ / 8
  have hr : 0 < r := by dsimp [r]; positivity
  have hrq : r < 1 / 4 := by dsimp [r]; linarith
  have hC : AnalyticOnNhd ℂ C (ball (0 : ℂ) ρ) :=
    ((hA.div_const.add (analyticOnNhd_id.mul hA.deriv)).neg).div_const
  have hroot : (Real.sqrt ρ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hC0 : C 0 ≠ 0 := by
    change jointRadicalCoefficient ρ A 0 ≠ 0
    rw [jointRadicalCoefficient_zero]
    exact div_ne_zero (neg_ne_zero.mpr hA0) (mul_ne_zero (by norm_num) hroot)
  have hm (z : ℂ) (hz : z ∈ closedBall (1 : ℂ) (2 * r)) : 1 - z ∈ ball (0 : ℂ) ρ := by
    have hn : ‖z - 1‖ ≤ 2 * r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    rw [mem_ball, dist_zero_right, norm_sub_rev]
    dsimp [r] at hn
    linarith
  have hα : AnalyticOnNhd ℂ (jointRadicalAlpha ρ A) (closedBall (1 : ℂ) (2 * r)) := by
    intro z hz
    exact ((hC _ (hm z hz)).comp (analyticAt_const.sub analyticAt_id)).div_const
  have hβ' : AnalyticOnNhd ℂ (fun z => β (1 - z)) (closedBall (1 : ℂ) (2 * r)) := by
    intro z hz
    exact (hβ _ (hm z hz)).comp (analyticAt_const.sub analyticAt_id)
  have hC0' : jointRadicalCoefficient ρ A 0 ≠ 0 := hC0
  have hα1 : jointRadicalAlpha ρ A 1 = 1 := by simp [jointRadicalAlpha, hC0']
  have hlocal (z : ℂ) (hz : z ∈ ball (1 : ℂ) (2 * r)) (hs : z ∈ borelSlit) :
      slitBorelH z = C 0 * (Complex.sqrt (1 - z))⁻¹ * jointRadicalAlpha ρ A z + β (1 - z) := by
    have hmz := pair_borelSlit_mem_local_domain (by linarith : ρ ≤ 1)
      (hm z (ball_subset_closedBall hz)) (by simpa only [sub_sub_cancel] using hs)
    have hf := he _ hmz
    rw [sub_sub_cancel] at hf
    rw [hf]
    unfold jointRadicalAlpha
    dsimp only [C]
    field_simp [hC0']
  let D : CCHData := { actualCCHData with
    S := C 0
    α := jointRadicalAlpha ρ A
    β := fun z => β (1 - z)
    r := r
    r_pos := hr
    r_small := hrq
    alpha_analytic := hα
    beta_analytic := hβ'
    alpha_one := hα1
    local_form := hlocal }
  refine ⟨D, actualCCHData_H0, hC0, ?_⟩
  intro n
  exact jointRadicalAlpha_gamma_coeff hρ hρq hA hA0 hAd n

/-- The actual ordered jump, normalized by its proved symbolic multiplier. -/
def nativeNormalizedJump (φ x : ℝ) : ℂ :=
  (Real.rpow x (1 / 2) : ℂ) * exp (x : ℂ) * orderedLaplaceJump φ x /
    nativeStokesMultiplier

def normalizedLocalCoefficient (D : CCHData) (n : ℕ) : ℂ :=
  ((-2 * I) * D.S) / nativeStokesMultiplier *
    (Real.Gamma ((1 / 2 : ℝ) + (n : ℝ)) : ℂ) * WP.coeff (fun z => D.α (1 + z)) n

lemma normalizedLocalPolynomial_scale (D : CCHData) (L : ℕ) (x : ℝ) :
    nativeStokesMultiplier *
      (∑ j ∈ Finset.range L, normalizedLocalCoefficient D j / (x : ℂ) ^ j) =
    ((-2 * I) * D.S) * (∑ j ∈ Finset.range L,
      (Real.Gamma ((1 / 2 : ℝ) + (j : ℝ)) / x ^ j) •
        WP.coeff (fun z => D.α (1 + z)) j) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.real_smul]
  unfold normalizedLocalCoefficient
  push_cast
  field_simp [nativeStokesMultiplier_ne_zero]

lemma normalizedJump_local_gevrey (D : CCHData) (hH : D.H₀ = slitBorelH)
    (φ : ℝ) (hφ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    ∃ C B R : ℝ, 0 < C ∧ 0 < B ∧ 0 < R ∧ ∀ L : ℕ, ∀ x : ℝ, R ≤ x →
      ‖nativeNormalizedJump φ x -
        ∑ j ∈ Finset.range L, normalizedLocalCoefficient D j / (x : ℂ) ^ j‖ ≤
      C * B ^ L * (L.factorial : ℝ) / x ^ L := by
  obtain ⟨ψ, C, B, R, hψ, hψπ, hC, hB, hR, he⟩ :=
    WP.Analysis.cch_rescaled_jump_gevrey D
  obtain ⟨T, _, ht⟩ := orderedLaplaceJump_angle_independent φ ψ hφ hφπ hψ hψπ
  have hn : 0 < ‖nativeStokesMultiplier‖ := norm_pos_iff.mpr nativeStokesMultiplier_ne_zero
  refine ⟨C / ‖nativeStokesMultiplier‖, B, max R T,
    div_pos hC hn, hB, lt_max_of_lt_left hR, ?_⟩
  intro L x hx
  have hh := he L x ((le_max_left _ _).trans hx)
  have hid : nativeStokesMultiplier * nativeNormalizedJump φ x =
      ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) * exp (x : ℂ) *
        (laplaceAlong D.H₀ (-ψ) x - laplaceAlong D.H₀ ψ x) := by
    rw [hH]
    change nativeStokesMultiplier * nativeNormalizedJump φ x =
      ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) * exp (x : ℂ) * orderedLaplaceJump ψ x
    rw [← ht x ((le_max_right _ _).trans hx)]
    unfold nativeNormalizedJump
    field_simp [nativeStokesMultiplier_ne_zero]
    simp only [Real.rpow_eq_pow, mul_comm]
  rw [← hid, ← normalizedLocalPolynomial_scale, ← mul_sub] at hh
  calc
    _ = ‖nativeStokesMultiplier * (nativeNormalizedJump φ x -
        ∑ j ∈ Finset.range L, normalizedLocalCoefficient D j / (x : ℂ) ^ j)‖ /
          ‖nativeStokesMultiplier‖ := by rw [norm_mul]; field_simp
    _ ≤ (C * B ^ L * (L.factorial : ℝ) / x ^ L) / ‖nativeStokesMultiplier‖ :=
      div_le_div_of_nonneg_right hh hn.le
    _ = _ := by ring

lemma normalizedJump_hasExpansion (D : CCHData) (hH : D.H₀ = slitBorelH)
    (φ : ℝ) (hφ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    HasComplexInversePowerExpansion (nativeNormalizedJump φ) (normalizedLocalCoefficient D) := by
  obtain ⟨C, B, R, hC, hB, hR, he⟩ := normalizedJump_local_gevrey D hH φ hφ hφπ
  intro K
  exact ⟨C * B ^ (K + 1) * ((K + 1).factorial : ℝ), R, by positivity, hR, he (K + 1)⟩

lemma actual_normalizedLocalCoefficient_zero : normalizedLocalCoefficient actualCCHData 0 = 1 := by
  have hΓ : (Real.Gamma (1 / 2) : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.Gamma_one_half_eq]
  have hcoeff : WP.coeff (fun z => actualCCHData.α (1 + z)) 0 = 1 := by
    simpa only [WP.coeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, add_zero] using actualCCHData.alpha_one
  have hS : actualCCHData.S = actualCCHLocalS := actualCCHData_local_witness.1
  simp only [normalizedLocalCoefficient, Nat.cast_zero, add_zero, hcoeff, mul_one, hS, hΓ]
  unfold nativeStokesMultiplier
  field_simp [actualCCHLocal_spec.2.2.2.2.2.1,
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- The all-order coefficient table is identified on the original actual local
form by uniqueness, using a second genuinely constructed form of the same H0. -/
theorem actual_normalizedLocalCoefficient (n : ℕ) :
    normalizedLocalCoefficient actualCCHData n = (jumpCoefficient n : ℂ) := by
  obtain ⟨D, hH, _, hcoeff⟩ := exists_sameH_canonical_local_coefficients
  have hp : 0 < Real.pi / 4 := by positivity
  have hp' : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hid := complex_inverse_power_expansion_unique _ _ _
    (normalizedJump_hasExpansion actualCCHData actualCCHData_H0 _ hp hp')
    (normalizedJump_hasExpansion D hH _ hp hp')
  let scale : ℂ := ((-2 * I) * D.S) / nativeStokesMultiplier * (Real.sqrt Real.pi : ℂ)
  have he (j : ℕ) : normalizedLocalCoefficient D j = scale * (jumpCoefficient j : ℂ) := by
    unfold normalizedLocalCoefficient
    rw [mul_assoc, hcoeff]
    dsimp [scale]
    ring
  have hscale : scale = 1 := by
    have hh := congrFun hid 0
    rw [actual_normalizedLocalCoefficient_zero, he, jumpCoefficient_zero] at hh
    simpa only [Rat.cast_one, mul_one] using hh.symm
  rw [congrFun hid, he, hscale, one_mul]

theorem actual_nativeNormalizedJump_gevrey (φ : ℝ) (hφ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    ∃ C B R : ℝ, 0 < C ∧ 0 < B ∧ 0 < R ∧ ∀ L : ℕ, ∀ x : ℝ, R ≤ x →
      ‖nativeNormalizedJump φ x -
        ∑ j ∈ Finset.range L, (jumpCoefficient j : ℂ) / (x : ℂ) ^ j‖ ≤
      C * B ^ L * (L.factorial : ℝ) / x ^ L := by
  simpa only [actual_normalizedLocalCoefficient] using
    normalizedJump_local_gevrey actualCCHData actualCCHData_H0 φ hφ hφπ

end WP.Analysis.PainleveOrderedJumpActual
