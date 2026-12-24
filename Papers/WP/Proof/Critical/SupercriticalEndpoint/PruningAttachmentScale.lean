import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedPairs
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEpsilonScale

/-! The scales of the cap, root-ancestor, and two root-centering terms in (Q.7). -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace WP.V5.Stage1.PruningAttachment

open WP WP.V5.DenseGeometry WP.V5.DenseScales WP.V5.Stage1.NestedPlanarOrbits

private theorem access_moment_scale_bound (N ε S c R δ : ℝ)
    (hN : 0 < N) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hS : 0 < S) (hc : 0 < c)
    (hNe : 1 ≤ N * ε) (hScale : c * N ≤ Real.sqrt ε * S ^ 2)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    δ * (N * (R / S) ^ 3 * ε ^ (-(3 / 2) : ℝ) +
        (R / S) ^ 3 * ε ^ (-(2 : ℝ)) +
        (R / S) ^ 3 / N * ε ^ (-(7 / 2) : ℝ)) ≤
      (3 * ((Real.sqrt c) ^ 3)⁻¹) * δ * R ^ 3 *
        Real.sqrt ((N * ε ^ (3 / 2 : ℝ))⁻¹) := by
  let s := Real.sqrt ε
  let t := Real.sqrt s
  let m := Real.sqrt N
  let p := Real.sqrt c
  let τ := R / S
  have hs : 0 < s := Real.sqrt_pos.mpr hε
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have hm : 0 < m := Real.sqrt_pos.mpr hN
  have hp : 0 < p := Real.sqrt_pos.mpr hc
  have hsSq : s ^ 2 = ε := Real.sq_sqrt hε.le
  have htSq : t ^ 2 = s := Real.sq_sqrt hs.le
  have hmSq : m ^ 2 = N := Real.sq_sqrt hN.le
  have hpSq : p ^ 2 = c := Real.sq_sqrt hc.le
  have hτ : 0 ≤ τ := div_nonneg hR hS.le
  have hScale' : p * m ≤ S * t := by
    apply (sq_le_sq₀ (mul_nonneg hp.le hm.le) (mul_nonneg hS.le ht.le)).mp
    rw [mul_pow, mul_pow, hpSq, hmSq, htSq, mul_comm (S ^ 2)]
    exact hScale
  have hTh : τ ≤ R * t / (p * m) := by
    apply (le_div_iff₀ (mul_pos hp hm)).mpr
    calc
      τ * (p * m) = R * (p * m) / S := by dsimp [τ]; ring
      _ ≤ R * t := (div_le_iff₀ hS).mpr
        ((mul_le_mul_of_nonneg_left hScale' hR).trans_eq (by ring))
  let primary := N * τ ^ 3 / s ^ 3
  have hPrimary : 0 ≤ primary := by
    exact div_nonneg (mul_nonneg hN.le (pow_nonneg hτ _)) (pow_nonneg hs.le _)
  have hPrimaryBound : primary ≤ (p ^ 3)⁻¹ * R ^ 3 * (m * t ^ 3)⁻¹ := by
    calc
      primary ≤ N * (R * t / (p * m)) ^ 3 / s ^ 3 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ hTh _) hN.le) (pow_nonneg hs.le _)
      _ = _ := by
        rw [← hmSq, ← htSq]
        field_simp [hp.ne', hm.ne', ht.ne']
  have hSone : s ≤ 1 := by simpa [s] using Real.sqrt_le_sqrt hε₁
  have hεs : ε ≤ s := hsSq ▸ (show s ^ 2 ≤ s by
    simpa [pow_two] using mul_le_of_le_one_right hs.le hSone)
  have hNs : 1 ≤ N * s := hNe.trans (mul_le_mul_of_nonneg_left hεs hN.le)
  have hOne : (N * s)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ (mul_pos hN hs)).mpr (by simpa using hNs)
  have hTwo : ((N * ε) ^ 2)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ (sq_pos_of_pos (mul_pos hN hε))).mpr
      (by simpa using pow_le_pow_left₀ zero_le_one hNe 2)
  have hSecond : τ ^ 3 / s ^ 4 ≤ primary := by
    rw [show τ ^ 3 / s ^ 4 = primary * (N * s)⁻¹ by
      dsimp only [primary]
      field_simp [hN.ne', hs.ne']]
    exact mul_le_of_le_one_right hPrimary hOne
  have hThird : τ ^ 3 / N / s ^ 7 ≤ primary := by
    rw [show τ ^ 3 / N / s ^ 7 = primary * ((N * ε) ^ 2)⁻¹ by
      dsimp only [primary]
      rw [← hsSq]
      field_simp [hN.ne', hs.ne']]
    exact mul_le_of_le_one_right hPrimary hTwo
  have hPow (j : ℕ) : ε ^ ((1 / 2 : ℝ) * j) = s ^ j := by
    rw [Real.rpow_mul_natCast hε.le, ← Real.sqrt_eq_rpow]
  have hExp3 : ε ^ (3 / 2 : ℝ) = s ^ 3 := by
    convert hPow 3 using 1 <;> norm_num
  have hExp4 : ε ^ (2 : ℝ) = s ^ 4 := by
    convert hPow 4 using 1 <;> norm_num
  have hExp7 : ε ^ (7 / 2 : ℝ) = s ^ 7 := by
    convert hPow 7 using 1 <;> norm_num
  have hEta : Real.sqrt ((N * ε ^ (3 / 2 : ℝ))⁻¹) = (m * t ^ 3)⁻¹ := by
    rw [Real.sqrt_inv, hExp3, ← hmSq, ← htSq,
      show m ^ 2 * (t ^ 2) ^ 3 = (m * t ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hEta, Real.rpow_neg hε.le, Real.rpow_neg hε.le, Real.rpow_neg hε.le,
    hExp3, hExp4, hExp7]
  change δ * (N * τ ^ 3 * (s ^ 3)⁻¹ + τ ^ 3 * (s ^ 4)⁻¹ + τ ^ 3 / N * (s ^ 7)⁻¹) ≤ _
  simp only [← div_eq_mul_inv]
  calc
    _ ≤ δ * (primary + primary + primary) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hSecond) hThird) hδ
    _ ≤ δ * (3 * ((p ^ 3)⁻¹ * R ^ 3 * (m * t ^ 3)⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ hδ
      linarith only [hPrimaryBound]
    _ = _ := by ring

/-- Uniformly along the actual dense WP parameters, the three positive
moment scales in (Q.7) have the common bound C δ R³ √η. Here τ = R/S. -/
theorem dense_attachment_moment_scales_le_uniform (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop, ∀ R δ : ℝ, 0 ≤ R → 0 ≤ δ →
      let ε := denseEpsilon g (n g)
      let τ := R / denseS P g (n g)
      δ * ((n g : ℝ) * τ ^ 3 * ε ^ (-(3 / 2) : ℝ) +
        τ ^ 3 * ε ^ (-(2 : ℝ)) + τ ^ 3 / (n g : ℝ) * ε ^ (-(7 / 2) : ℝ)) ≤
      C * δ * R ^ 3 * Real.sqrt (denseEta g (n g)) := by
  obtain ⟨c, _, hc, _, hScales⟩ := dense_retained_pair_scale_bounds_uniform P
  refine ⟨3 * ((Real.sqrt c) ^ 3)⁻¹, by positivity, ?_⟩
  intro n hn
  have hεN := (actual_epsilon_cusp_genus_ratio n hn).eventually
    (eventually_gt_nhds (show (1 : ℝ) < 5 / 2 by norm_num))
  have hN := (WP.V5.DenseShifts.dense_cusps_tendsto n hn).eventually_ge_atTop 1
  filter_upwards [hScales n hn, hεN, hN, eventually_ge_atTop 1] with
    g ⟨hε, hε₁, hS, hscale, _⟩ hgε hgN hg
  intro R δ hR hδ
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hεN' : 1 ≤ (n g : ℝ) * denseEpsilon g (n g) := by
    have h := (lt_div_iff₀ (show 0 < (g : ℝ) by positivity)).mp hgε
    linarith
  exact access_moment_scale_bound (n g) (denseEpsilon g (n g)) (denseS P g (n g)) c R δ
    (by exact_mod_cast (show 0 < n g by omega)) hε hε₁ hS hc hεN' hscale hR hδ

theorem dense_attachment_moment_scales_le (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, ∀ R δ : ℝ, 0 ≤ R → 0 ≤ δ →
      let ε := denseEpsilon g (n g)
      let τ := R / denseS P g (n g)
      δ * ((n g : ℝ) * τ ^ 3 * ε ^ (-(3 / 2) : ℝ) +
        τ ^ 3 * ε ^ (-(2 : ℝ)) + τ ^ 3 / (n g : ℝ) * ε ^ (-(7 / 2) : ℝ)) ≤
      C * δ * R ^ 3 * Real.sqrt (denseEta g (n g)) := by
  obtain ⟨K, hK, h⟩ := dense_attachment_moment_scales_le_uniform P
  exact ⟨K, hK, h n hn⟩

end WP.V5.Stage1.PruningAttachment
