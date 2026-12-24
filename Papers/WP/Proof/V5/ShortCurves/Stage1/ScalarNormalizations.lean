import Papers.WP.Proof.V5.ShortCurves.Definitions
import Papers.WP.Proof.Marked.UnmarkedReduction

/-! Exact source zero-density length scale and complete Gamma-profile
convolutions. These finite/scalar proofs use no external admission. -/

noncomputable section
namespace WP.V5.Stage1.ShortTight
open Set Finset
open scoped BigOperators

lemma tight_scale_zero_proved : WP.tightScale 0 = 1 := by
  rw [WP.tightScale, WP.densityY_zero_parameter, WP.r_zero_parameter]
  have he : 2 * (Real.pi ^ 2 / 2) = Real.pi ^ 2 := by ring
  rw [he, Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos, div_self Real.pi_ne_zero]

lemma gamma_allocation_comparison (Q : ℕ) (hQ : 1 ≤ Q) (N : ℕ) :
    WP.TightSeparating.gammaAllocation Q N ≤
      (Real.sqrt (Q : ℝ) * (3 : ℝ) ^ Q) *
        WP.TightSeparating.gammaWeight (N + 1) := by
  have hn : 0 ≤ WP.TightSeparating.gammaAllocation Q N := by
    unfold WP.TightSeparating.gammaAllocation
    exact Finset.sum_nonneg fun l _ => Finset.prod_nonneg fun i _ =>
      (WP.TightSeparating.gammaWeight_pos (l i + 1) (by omega)).le
  have hroot : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt ((N + Q : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show N + 1 ≤ N + Q by omega))
  have hbound := WP.TightSeparating.gamma_allocation_sqrt_bound Q N
  have h : WP.TightSeparating.gammaAllocation Q N * Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
      Real.sqrt (Q : ℝ) * (3 : ℝ) ^ Q * (N.factorial : ℝ) := by
    calc
      _ = Real.sqrt ((N + 1 : ℕ) : ℝ) * WP.TightSeparating.gammaAllocation Q N := by ring
      _ ≤ Real.sqrt ((N + Q : ℕ) : ℝ) * WP.TightSeparating.gammaAllocation Q N :=
        mul_le_mul_of_nonneg_right hroot hn
      _ ≤ _ := hbound
  rw [WP.TightSeparating.gammaWeight, Nat.cast_add, Nat.cast_one,
    Real.Gamma_nat_eq_factorial, ← mul_div_assoc]
  exact (le_div_iff₀ (by positivity : 0 < Real.sqrt ((N : ℝ) + 1))).mpr
    (by simpa only [Nat.cast_add, Nat.cast_one] using h)

lemma gammaAllocation_two (N : ℕ) :
    WP.TightSeparating.gammaAllocation 2 N =
      ∑ j ∈ Finset.range (N + 1),
        WP.TightSeparating.gammaWeight (j + 1) *
          WP.TightSeparating.gammaWeight (N - j + 1) := by
  let S : PowerSeries ℝ := PowerSeries.mk fun j => WP.TightSeparating.gammaWeight (j + 1)
  have he : WP.TightSeparating.gammaAllocation 2 N = PowerSeries.coeff N (S ^ 2) := by
    rw [PowerSeries.coeff_pow]
    simp only [WP.TightSeparating.gammaAllocation, S, PowerSeries.coeff_mk]
  rw [he, pow_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [S, PowerSeries.coeff_mk]

lemma gamma_two_vertex_eq_allocation (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (∑ a ∈ Finset.Icc 1 (ℓ - 1),
      WP.TightSeparating.gammaWeight a * WP.TightSeparating.gammaWeight (ℓ - a)) =
        WP.TightSeparating.gammaAllocation 2 (ℓ - 2) := by
  rw [gammaAllocation_two]
  apply Finset.sum_bij (fun a _ => a - 1)
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    simp only [Finset.mem_Icc] at ha hb
    omega
  · intro b hb
    have hb' := Finset.mem_range.mp hb
    exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    have ha1 : a - 1 + 1 = a := by omega
    have ha2 : ℓ - 2 - (a - 1) + 1 = ℓ - a := by omega
    rw [ha1, ha2]

/-- Complete original two-vertex and every-fixed-Q source target. -/
theorem gamma_profile_convolution_proved :
    (∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 2 ≤ ℓ →
      (∑ a ∈ Finset.Icc 1 (ℓ - 1),
        WP.TightSeparating.gammaWeight a * WP.TightSeparating.gammaWeight (ℓ - a)) ≤
        C * WP.TightSeparating.gammaWeight (ℓ - 1)) ∧
    (∀ Q : ℕ, 1 ≤ Q → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      WP.TightSeparating.gammaAllocation Q N ≤
        C * WP.TightSeparating.gammaWeight (N + 1)) := by
  constructor
  · refine ⟨Real.sqrt 2 * (3 : ℝ) ^ 2, by positivity, ?_⟩
    intro ℓ hℓ
    rw [gamma_two_vertex_eq_allocation ℓ hℓ]
    simpa only [Nat.cast_ofNat, show ℓ - 2 + 1 = ℓ - 1 by omega] using
      gamma_allocation_comparison 2 (by omega) (ℓ - 2)
  · intro Q hQ
    refine ⟨Real.sqrt (Q : ℝ) * (3 : ℝ) ^ Q, ?_, fun N =>
      gamma_allocation_comparison Q hQ N⟩
    have hQr : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
    exact mul_pos (Real.sqrt_pos.mpr hQr) (by positivity)

end WP.V5.Stage1.ShortTight
