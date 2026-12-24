module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.ContDiff.Operations

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace WP.V5.Spectral.CuspPointH1

local notation "Plane" => ℝ × ℝ

/-- Removing a small supported part of a test produces a compact smooth test
vanishing around the origin. Both the small part and each directional derivative
have the critical two-dimensional size bound. -/
theorem exists_scaled_compact_tests (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : Plane) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ e : ℕ → Plane → ℝ,
      (∀ n, ContDiff ℝ ∞ (e n)) ∧
      (∀ n, tsupport (e n) ⊆ tsupport φ) ∧
      (∀ n, tsupport (fun p ↦ φ p - e n p) ⊆ tsupport φ \ {0}) ∧
      (∀ n, tsupport (e n) ⊆ closedBall 0 ((n : ℝ) + 1)⁻¹) ∧
      (∀ n p, ‖e n p‖ ≤ c * ((n : ℝ) + 1)) ∧
      (∀ n p, ‖fderiv ℝ (e n) p v‖ ≤ c * ((n : ℝ) + 1)) := by
  obtain ⟨b, hb, hb01, hbs, hbOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (s := ball (0 : Plane) 1)
      (t := closedBall (0 : Plane) (1 / 2)) isOpen_ball isClosed_closedBall
      (closedBall_subset_ball (by norm_num))
  have hbt : tsupport b ⊆ closedBall (0 : Plane) 1 := by
    rw [tsupport, hbs]
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset isClosed_closure hbt
  obtain ⟨A, hA⟩ := hφc.exists_bound_of_continuous hφ.continuous
  obtain ⟨B, hB⟩ := (hφc.fderiv_apply ℝ v).exists_bound_of_continuous
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨D, hD⟩ := (hbc.fderiv_apply ℝ v).exists_bound_of_continuous
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hD0 := (norm_nonneg _).trans (hD 0)
  let a (n : ℕ) : ℝ := (n : ℝ) + 1
  have ha (n : ℕ) : 1 ≤ a n := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let scale (n : ℕ) : Plane →L[ℝ] Plane := a n • ContinuousLinearMap.id ℝ Plane
  have hscale (n : ℕ) (p : Plane) : scale n p = a n • p := rfl
  let e (n : ℕ) (p : Plane) := φ p * b (scale n p)
  have heφ (n : ℕ) : tsupport (e n) ⊆ tsupport φ := by
    refine closure_mono fun p hp ↦ ?_
    change e n p ≠ 0 at hp
    change φ p ≠ 0
    intro hzero
    exact hp (by simp [e, hzero])
  have heNear (n : ℕ) : tsupport (fun p ↦ φ p - e n p) ⊆ tsupport φ \ {0} := by
    refine subset_sdiff.mpr ⟨?_, disjoint_singleton_right.mpr ?_⟩
    · refine closure_mono fun p hp ↦ ?_
      change φ p - e n p ≠ 0 at hp
      change φ p ≠ 0
      intro hzero
      exact hp (by simp [e, hzero])
    · have hscale0 : Tendsto (scale n) (𝓝 (0 : Plane)) (𝓝 0) := by
        simpa only [map_zero] using (scale n).continuous.continuousAt.tendsto (x := (0 : Plane))
      have ht : ∀ᶠ p in 𝓝 (0 : Plane), scale n p ∈ closedBall (0 : Plane) (1 / 2) :=
        hscale0.eventually (closedBall_mem_nhds (0 : Plane) (by norm_num : 0 < (1 / 2 : ℝ)))
      have hzero : (fun p ↦ φ p - e n p) =ᶠ[𝓝 (0 : Plane)] 0 :=
        ht.mono fun p hp ↦ by simp [e, (hbOne _).mp hp]
      exact notMem_tsupport_iff_eventuallyEq.mpr hzero
  have heBall (n : ℕ) : tsupport (e n) ⊆ closedBall 0 (a n)⁻¹ := by
    refine closure_minimal (fun p hp ↦ ?_) isClosed_closedBall
    have hp' : scale n p ∈ ball (0 : Plane) 1 := by
      rw [← hbs]
      change b (scale n p) ≠ 0
      intro hzero
      exact hp (by simp [e, hzero])
    rw [mem_ball_zero_iff, hscale, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ha n])] at hp'
    rw [mem_closedBall_zero_iff, ← one_div]
    exact (le_div_iff₀ (by linarith [ha n])).mpr (by simpa [mul_comm] using hp'.le)
  have heB (n : ℕ) (p : Plane) : ‖e n p‖ ≤ A := by
    have hbB : ‖b (scale n p)‖ ≤ 1 := by
      have h := hb01 (mem_range_self (scale n p))
      simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
    rw [show e n p = φ p * b (scale n p) by rfl, norm_mul]
    exact (mul_le_mul (hA p) hbB (norm_nonneg _) hA0).trans_eq (mul_one _)
  have hdE (n : ℕ) (p : Plane) :
      fderiv ℝ (e n) p v = fderiv ℝ φ p v * b (scale n p) +
        φ p * (a n * fderiv ℝ b (scale n p) v) := by
    have hφp := (hφ.differentiable (by simp) p).hasFDerivAt
    have hbp := ((hb.differentiable (by simp) (scale n p)).hasFDerivAt.comp p
      (scale n).hasFDerivAt)
    change fderiv ℝ (φ * (b ∘ scale n)) p v = _
    rw [(hφp.mul hbp).fderiv]
    simp [hscale, mul_comm, add_comm, smul_eq_mul]
  have hdB (n : ℕ) (p : Plane) :
      ‖fderiv ℝ (e n) p v‖ ≤ B + A * (a n * D) := by
    have hbB : ‖b (scale n p)‖ ≤ 1 := by
      have h := hb01 (mem_range_self (scale n p))
      simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
    rw [hdE]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [norm_mul, mul_one] using mul_le_mul (hB p) hbB (norm_nonneg _) hB0
    · rw [norm_mul, norm_mul, Real.norm_eq_abs (a n), abs_of_nonneg (by linarith [ha n])]
      gcongr
      · exact hA p
      · exact hD (scale n p)
  refine ⟨A + B + A * D, by positivity, e, ?_, heφ, heNear, heBall, ?_, ?_⟩
  · intro n
    exact hφ.mul (hb.comp (scale n).contDiff)
  · intro n p
    exact (heB n p).trans (by nlinarith [ha n, mul_nonneg hA0 hD0])
  · intro n p
    exact (hdB n p).trans (by nlinarith [ha n, mul_nonneg hA0 hD0])

end WP.V5.Spectral.CuspPointH1
