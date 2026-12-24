import Papers.WP.Proof.Intersection.Uniqueness
import Papers.WP.Proof.Statements.QuantitativeCuspLocal
import Papers.WP.Proof.Volumes.BoundaryTiltContinuity
import Papers.WP.Proof.Volumes.OriginNormalizerLower

/-! The exact parent saddle probability (S.3) of Appendix S. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CriticalMovingNumerics

open WP.Analysis Set Filter
open scoped Topology

/-- The parent saddle lies between fixed multiples of `n/g` and has the lower
local probability of (S.3). The bound holds for `g ≥ C*n`, which includes the
source range `g ≥ C*(n+t²)`.
All constants precede the numerical intersection theory and all indices. -/
theorem sublinear_parent_mass :
    ∃ c C : ℝ, ∃ n₀ : ℕ, ∃ x₀ y : ℝ,
      0 < c ∧ 1 ≤ C ∧ 2 ≤ n₀ ∧ 0 < x₀ ∧ x₀ < y ∧ y < xCritical ∧
      ∀ (P : PsiTheory) (g n : ℕ), n₀ ≤ n → C * (n : ℝ) ≤ g →
        ∀ x ∈ Ioo (0 : ℝ) xCritical,
          (2 * (g : ℝ) - 1) * Psi x = (n : ℝ) - 1 →
          (n : ℝ) / (16 * (g : ℝ)) ≤ x ∧ x ≤ (n : ℝ) / (g : ℝ) ∧
          x ≤ x₀ ∧
          c / Real.sqrt n ≤
            realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) * x ^ (n - 1) / markedF P g 1 x := by
  obtain ⟨rP, hrP, hrPc, hP⟩ := Psi_origin_lower
  obtain ⟨rV, hrV, hrVc, hV⟩ := eulerPsi_origin_upper
  let x₀ := min rP rV
  have hx₀ : 0 < x₀ := lt_min hrP hrV
  have hx₀c : x₀ < xCritical := (min_le_left rP rV).trans_lt hrPc
  let y := (x₀ + xCritical) / 2
  have hxy : x₀ < y := by dsimp [y]; linarith
  have hyc : y < xCritical := by dsimp [y]; linarith
  let C := max 1 (2 / x₀)
  have hC₁ : 1 ≤ C := le_max_left _ _
  have hC₀ : 0 < C := zero_lt_one.trans_le hC₁
  have hCx : 2 ≤ C * x₀ := (div_le_iff₀ hx₀).mp (le_max_right _ _)
  let A := 1 / Real.sqrt (2 * Real.pi)
  have hA : 0 < A := by dsimp [A]; positivity
  by_cases hex : Nonempty PsiTheory
  · obtain ⟨P₀⟩ := hex
    obtain ⟨B, κ, M₀, _, hκ, _, hLocal⟩ := quantitative_cusp_local P₀ 1 (by decide)
    have hlim : Tendsto (fun t : ℝ => B * t.rpow (-κ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hκ).const_mul B
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds (by linarith : 0 < A / 2)))
    obtain ⟨N, hN⟩ := exists_nat_ge (max M M₀ + 1)
    let n₀ := max 2 N
    refine ⟨A / 4, C, n₀, x₀, y, by positivity, hC₁, le_max_left _ _, hx₀, hxy, hyc, ?_⟩
    intro P g n hn hgen x hx hsaddle
    have hP₀ : P = P₀ := P.eq_of_unique P₀
    subst P₀
    have hn₂ : 2 ≤ n := (le_max_left 2 N).trans hn
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
    have hnpos : (0 : ℝ) < n := by linarith
    have hng : (n : ℝ) ≤ g := by
      calc
        (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right hC₁ hnpos.le
        _ ≤ g := hgen
    have hgpos : (0 : ℝ) < g := hnpos.trans_le hng
    have hg₁ : 1 ≤ g := by
      have : (1 : ℝ) ≤ g := by linarith
      exact_mod_cast this
    let h : ℝ := 2 * (g : ℝ) - 1
    have hhg : (g : ℝ) ≤ h := by dsimp [h]; linarith
    have hh : 0 < h := hgpos.trans_le hhg
    have hcomp : (complexity g 1 : ℝ) = h := by
      have he : complexity g 1 = 2 * g - 1 := by unfold complexity; omega
      rw [he, Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num [h]
    have hmean : h * Psi x = (n : ℝ) - 1 := hsaddle
    have hpsi_pos : 0 < Psi x :=
      pos_of_mul_pos_right (hmean.symm ▸ (by linarith : 0 < (n : ℝ) - 1)) hh.le
    have hsmall : Psi x < x₀ := by
      have hCpsi : C * Psi x < 1 := by
        apply (mul_lt_mul_iff_right₀ hh).mp
        calc
          h * (C * Psi x) = C * (h * Psi x) := by ring
          _ = C * ((n : ℝ) - 1) := by rw [hmean]
          _ < C * (n : ℝ) := by nlinarith
          _ ≤ h := hgen.trans hhg
          _ = h * 1 := (mul_one _).symm
      have hCx₁ : 1 < C * x₀ := by linarith
      exact (mul_lt_mul_iff_right₀ hC₀).mp (hCpsi.trans hCx₁)
    have hxsmall : x ≤ x₀ := by
      by_contra! hnot
      have hp₀ := hP x₀ ⟨hx₀.le, min_le_left _ _⟩
      have hm := Psi_strictMonoOn.monotoneOn ⟨hx₀, hx₀c⟩ hx hnot.le
      exact (not_lt_of_ge (hp₀.trans hm)) hsmall
    have hPsi : x ≤ Psi x := hP x ⟨hx.1.le, hxsmall.trans (min_le_left _ _)⟩
    have hEuler : euler Psi x ≤ 4 * x := hV x ⟨hx.1.le, hxsmall.trans (min_le_right _ _)⟩
    have hPsiUpper : Psi x ≤ 4 * x := (WP.BoundaryConvolution.boundary_variance_ge_mean x hx).trans hEuler
    refine ⟨?_, ?_, hxsmall, ?_⟩
    · apply (div_le_iff₀ (by positivity : 0 < 16 * (g : ℝ))).mpr
      have hxh := mul_le_mul_of_nonneg_left hPsiUpper hh.le
      have hh₂g : h ≤ 2 * (g : ℝ) := by dsimp [h]; linarith
      have hh₂gx := mul_le_mul_of_nonneg_right hh₂g (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hx.1.le)
      nlinarith [hmean]
    · apply (le_div_iff₀ hgpos).mpr
      have hxg := mul_le_mul_of_nonneg_left hPsi hh.le
      have hxgh := mul_le_mul_of_nonneg_right hhg hx.1.le
      nlinarith [hmean]
    have hnN : (N : ℝ) ≤ n := by
      exact_mod_cast (le_trans (le_max_right 2 N) hn)
    have hnM : M ≤ (n : ℝ) - 1 := by linarith [le_max_left M M₀]
    have hnM₀ : M₀ ≤ (n : ℝ) - 1 := by linarith [le_max_right M M₀]
    have hmin : min h (h * Psi x) = (n : ℝ) - 1 := by
      rw [hmean]
      apply min_eq_right
      linarith
    have hkCast : (((n - 1 : ℕ) : ℤ) : ℝ) = (n : ℝ) - 1 := by
      rw [Int.cast_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    have hErr := hLocal g x hx (by rw [hcomp, hmin]; exact hnM₀) ((n - 1 : ℕ) : ℤ)
    rw [hcomp, hmin, hkCast, hmean] at hErr
    simp only [Int.natCast_nonneg, ite_eq_left, Int.toNat_natCast, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      neg_zero, zero_div, Real.exp_zero] at hErr
    let σ := Real.sqrt (h * euler Psi x)
    have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hh
      (hpsi_pos.trans_le (WP.BoundaryConvolution.boundary_variance_ge_mean x hx)))
    have hProb : A / 2 ≤ σ * cuspMass P g 1 (n - 1) x := by
      have ht := (abs_le.mp hErr).1
      have he := hM _ hnM
      change - (B * ((n : ℝ) - 1).rpow (-κ)) ≤ σ * cuspMass P g 1 (n - 1) x - A at ht
      linarith
    have hMass : 0 ≤ cuspMass P g 1 (n - 1) x := by
      by_contra! hm
      have hneg := mul_neg_of_pos_of_neg hσ hm
      linarith
    have hσBound : σ ≤ 2 * Real.sqrt n := by
      have he : h * euler Psi x ≤ 4 * (n : ℝ) := by
        have h₁ := mul_le_mul_of_nonneg_left hEuler hh.le
        have h₂ := mul_le_mul_of_nonneg_left hPsi hh.le
        nlinarith [hmean]
      calc
        σ ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt he
        _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    change (A / 4) / Real.sqrt n ≤ cuspMass P g 1 (n - 1) x
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hnpos)).mpr
    have hupper := mul_le_mul_of_nonneg_right hσBound hMass
    nlinarith
  · refine ⟨A / 4, C, 2, x₀, y, by positivity, hC₁, le_rfl, hx₀, hxy, hyc, ?_⟩
    intro P
    exact (hex ⟨P⟩).elim

end WP.V5.Stage1.CriticalMovingNumerics
