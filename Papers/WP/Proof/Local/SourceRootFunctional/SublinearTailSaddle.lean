import Papers.WP.Proof.Local.SourceRootFunctional.SublinearTailAnalytic
import Papers.WP.Proof.Spectral.Scalar.SublinearCoefficientRatio

/-! Apply the sublinear coefficient ratio at the saddle to the actual
positively truncated coefficient dictionary. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.RootFunctional

open Finset Set PowerSeries WP.Analysis WP.PositiveConvolution WP.External
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CriticalMovingNumerics
open scoped Topology

private theorem half_block_quotient_le (g b : ℕ) (hb : 0 < b) (hbg : b ≤ g) :
    (g : ℝ) / (2 * (b : ℝ)) ≤ (g / b : ℕ) := by
  have hq := Nat.div_pos hbg hb
  have hbq : b ≤ b * (g / b) := by
    simpa only [mul_one] using Nat.mul_le_mul_left b (show 1 ≤ g / b from hq)
  have h : g ≤ 2 * b * (g / b) := calc
    g = b * (g / b) + g % b := (Nat.div_add_mod g b).symm
    _ ≤ b * (g / b) + b * (g / b) :=
      Nat.add_le_add_left ((Nat.mod_lt g hb).le.trans hbq) _
    _ = 2 * b * (g / b) := by ring
  apply (div_le_iff₀ (by positivity)).mpr
  have h' : (g : ℝ) ≤ (2 : ℝ) * (b : ℝ) * ((g / b : ℕ) : ℝ) := by exact_mod_cast h
  simpa only [mul_comm (((g / b : ℕ) : ℝ)) (2 * (b : ℝ))] using h'

private theorem nonnegative_residual_at_real (R : ℂ → ℂ)
    (hR : AnalyticOnNhd ℂ R (Metric.ball 0 xCritical))
    (hjets : ∀ j, 0 ≤ realCoeff R j ∧ (coeff R j).im = 0)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    0 ≤ (R x).re ∧
      ((R x).re = 0 → ∀ z : ℂ, ‖z‖ < xCritical → R z = 0) := by
  have hs (z : ℂ) (hz : ‖z‖ < xCritical) :
      HasSum (fun j => coeff R j * z ^ j) (R z) :=
    analytic_ball_hasSum R xCritical xCritical_pos_parameter
      (fun w hw => hR w (by simpa only [Metric.mem_ball, dist_zero_right] using hw)) z hz
  have hre : HasSum (fun j => realCoeff R j * x ^ j) (R x).re := by
    have hre := Complex.reCLM.hasSum
      (hs x (by simpa only [Complex.norm_of_nonneg hx.1.le] using hx.2))
    change HasSum (fun j => (coeff R j * (x : ℂ) ^ j).re) (R x).re at hre
    simpa only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im,
      Complex.ofReal_re, mul_zero, sub_zero, realCoeff] using hre
  have hnonneg (j : ℕ) : 0 ≤ realCoeff R j * x ^ j :=
    mul_nonneg (hjets j).1 (pow_nonneg hx.1.le j)
  refine ⟨HasSum.nonneg hnonneg hre, ?_⟩
  intro hzero z hz
  have hCoeff (j : ℕ) : coeff R j = 0 := by
    have hle := hre.summable.le_tsum j (fun i _ => hnonneg i)
    rw [hre.tsum_eq, hzero] at hle
    have hprod := le_antisymm hle (hnonneg j)
    have hreZero : realCoeff R j = 0 :=
      (mul_eq_zero.mp hprod).resolve_right (pow_pos hx.1 j).ne'
    apply Complex.ext
    · exact hreZero
    · exact (hjets j).2
  have hs0 := hs z hz
  simp only [hCoeff, zero_mul] at hs0
  exact hs0.unique hasSum_zero

universe u v w

/-- (S.4) for the literal finite sum of truncated genus series in (S.6).
The residual may vanish, for instance when the truncation sum is empty. -/
theorem sum_sublinear_coefficient_ratio_at_saddle :
    ∃ K C : ℝ, ∃ n₀ : ℕ, 0 < K ∧ 1 ≤ C ∧ 2 ≤ n₀ ∧
      ∀ {ι : Type w} (s : Finset ι) (data : ι → ComplementaryAllocation)
        (P : PsiTheory) (r g n a b : ℕ), n₀ ≤ n → C * (n : ℝ) ≤ g →
        a ≤ n → 0 < b → b ≤ g →
        (∀ i ∈ s, (data i).g = g ∧ (data i).blocks = b) →
        (∀ i ∈ s, 2 * (data i).carrierGenus + (data i).slots ≤ g) →
        ∀ x ∈ Ioo (0 : ℝ) xCritical,
          (2 * (g : ℝ) - 1) * Psi x = (n : ℝ) - 1 →
          let F := ∑ i ∈ s, sublinearTruncatedSeries (data i) P r
          PowerSeries.coeff (n - a) F / realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤
            K * Real.sqrt b * x ^ ((a : ℤ) - 1) *
              ((realSeriesValue F (x : ℂ)).re / markedF P g 1 x) := by
  obtain ⟨K, C, n₀, hK, hC, hn₀, hRatio⟩ := sublinear_coefficient_ratio 2 (by norm_num)
  refine ⟨K, C, n₀, hK, hC, hn₀, ?_⟩
  intro ι s data P r g n a b hn hgen ha hb hbg hCommon hgeo x hx hsaddle
  obtain ⟨R, hR, hJets, hTaylor, hValues⟩ :=
    sum_sublinear_truncated_analytic_factor s data P r g b hCommon hgeo
  dsimp only
  rw [← hValues (by simpa only [Metric.mem_ball, dist_zero_right,
    Complex.norm_of_nonneg hx.1.le] using hx.2), ← hTaylor, realTaylor_coeff]
  obtain ⟨hRnonneg, hRzero⟩ := nonnegative_residual_at_real R hR hJets hx
  by_cases hpos : 0 < (R x).re
  · exact hRatio P g n b a (g / b) hn hgen hb ha
      (Nat.div_pos hbg hb) (half_block_quotient_le g b hb hbg) x hx hsaddle R hR hJets hpos
  · have hzero : (R x).re = 0 := le_antisymm (le_of_not_gt hpos) hRnonneg
    have hz := hRzero hzero
    have hRAtX : R x = 0 := hz _ (by simpa only [Complex.norm_of_nonneg hx.1.le] using hx.2)
    have hNear : (fun z => universalV P z ^ (g / b) * R z) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) xCritical_pos_parameter] with z hMem
      rw [hz z (by simpa only [Metric.mem_ball, dist_zero_right] using hMem), mul_zero]
    have hCoefficient : realCoeff (fun z => universalV P z ^ (g / b) * R z) (n - a) = 0 := by
      simp [WP.realCoeff, WP.coeff, hNear.iteratedDeriv_eq]
    simp [hCoefficient, hRAtX]

/-- The deficit-filtered WP label weight of (S.7) is bounded directly by
the value of its own analytic truncated series at the parent saddle.
No separate paper-specific convolution or coefficient estimate is assumed. -/
theorem sum_sublinear_label_at_saddle :
    ∃ K C : ℝ, ∃ n₀ : ℕ, 0 < K ∧ 1 ≤ C ∧ 2 ≤ n₀ ∧
      ∀ {ι : Type w} (s : Finset ι) (data : ι → ComplementaryAllocation)
        (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
        (r g n h a k sigma b : ℕ), n₀ ≤ n → C * (n : ℝ) ≤ g →
        2 * h + k ≤ g →
        (∀ i ∈ s, ((data i).g, (data i).n, (data i).carrierGenus, (data i).carrierCusps,
            (data i).slots, (data i).selfPairs, (data i).blocks) = (g, n, h, a, k, sigma, b)) →
        ∀ x ∈ Ioo (0 : ℝ) xCritical,
          (2 * (g : ℝ) - 1) * Psi x = (n : ℝ) - 1 →
          (∑ i ∈ s, sublinearTailWeight (data i) P G r) ≤
            ((n : ℝ) * (2 * Real.pi ^ 2) ^ ((sigma : ℤ) - k) / (a.factorial : ℝ)) *
              (cuspVolume G h (a + k) / (2 * Real.pi ^ 2) ^ dimension h (a + k)) *
                (K * Real.sqrt b * x ^ ((a : ℤ) - 1) *
                  ((realSeriesValue (∑ i ∈ s, sublinearTruncatedSeries (data i) P r) (x : ℂ)).re /
                    markedF P g 1 x)) := by
  obtain ⟨K, C, n₀, hK, hC, hn₀, hRatio⟩ := sum_sublinear_coefficient_ratio_at_saddle
  refine ⟨K, C, n₀, hK, hC, hn₀, ?_⟩
  intro ι s data P G r g n h a k sigma b hn hgen hgeo hCommon x hx hsaddle
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    have hf (j : ι) (hj : j ∈ s) :
        (data j).g = g ∧ (data j).n = n ∧ (data j).carrierGenus = h ∧
          (data j).carrierCusps = a ∧ (data j).slots = k ∧ (data j).selfPairs = sigma ∧
            (data j).blocks = b := by
      simpa only [Prod.mk.injEq] using hCommon j hj
    obtain ⟨_, hn', _, ha', hk', _, hb'⟩ := hf i hi
    have ha : a ≤ n := by
      have hc := (data i).cusp_budget
      rw [ha', hn'] at hc
      omega
    have hb : 0 < b := by
      have hr := (data i).root.isLt
      omega
    have hbk : b ≤ k := by
      have hDegrees : (data i).blocks ≤ ∑ j, (data i).degree j := by
        simpa using
          (Finset.sum_le_sum (s := (univ : Finset (Fin (data i).blocks)))
            (fun j _ => (data i).degree_pos j))
      have hSlots := (data i).slot_budget
      rw [← hb', ← hk']
      exact hDegrees.trans (by omega)
    have h2n := hn₀.trans hn
    have hng : (n : ℝ) ≤ g := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)).trans hgen
    have hng' : n ≤ g := by exact_mod_cast hng
    have hParent : Stable g n := by unfold Stable; omega
    have hRatio' := hRatio s data P r g n a b hn hgen ha hb (by omega)
      (fun j hj => ⟨(hf j hj).1, (hf j hj).2.2.2.2.2.2⟩)
      (fun j hj => by rw [(hf j hj).2.2.1, (hf j hj).2.2.2.2.1]; exact hgeo)
      x hx hsaddle
    have hDictionary := sum_sublinear_label_dictionary_truncated s data P G r g n h a k sigma
      (by omega) hParent (fun j hj => by
        obtain ⟨hg, hn, hh, ha, hk, hσ, _⟩ := hf j hj
        rw [hg, hn, hh, ha, hk, hσ])
    exact hDictionary.trans (mul_le_mul_of_nonneg_left hRatio' (by
      unfold cuspVolume wpVolume
      positivity))
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he, realSeriesValue_apply]

end WP.V5.RootFunctional
