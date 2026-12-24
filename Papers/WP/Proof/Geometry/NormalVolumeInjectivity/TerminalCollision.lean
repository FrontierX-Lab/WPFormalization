import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.FirstExponentialCollision
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Gauss lemma and the endpoint variation at the first exponential collision. -/

noncomputable section
set_option autoImplicit false
open Filter Function InnerProductSpace Metric Set
open scoped InnerProductSpace Topology

namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity

private theorem eventually_lt_threshold_of_deriv_neg_at_threshold
    {f : ℝ → ℝ} {df M : ℝ} (hf : HasDerivAt f df 0) (h0 : f 0 ≤ M)
    (hNeg : f 0 = M → df < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < M := by
  rcases lt_or_eq_of_le h0 with hLt | hEq
  · exact hf.continuousAt.continuousWithinAt.tendsto.eventually (Iio_mem_nhds hLt)
  · rw [← hEq]
    exact eventually_lt_initial_of_hasDerivAt_neg hf (hNeg hEq)

private theorem hasDerivAt_endpoint_line (q a : ℂ) :
    HasDerivAt (fun t : ℝ ↦ q + t • a) a 0 := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q

private theorem hasDerivAt_inverse_radial_energy {F : ℂ → ℂ} {x : ℂ} {L : ℂ ≃L[ℝ] ℂ}
    (hF : HasStrictFDerivAt F (L : ℂ →L[ℝ] ℂ) x)
    {m n : ℝ} (hGauss : ∀ u : ℂ, n * ⟪L x, L u⟫_ℝ = m * ⟪x, u⟫_ℝ) (a : ℂ) :
    let B := hF.localInverse F L x
    HasDerivAt (fun t : ℝ ↦ m * ‖B (F x + t • a)‖ ^ 2) (2 * n * ⟪L x, a⟫_ℝ) 0 := by
  intro B
  have hL : HasFDerivAt B (L.symm : ℂ →L[ℝ] ℂ) (F x + (0 : ℝ) • a) := by
    simpa only [zero_smul, add_zero] using hF.to_localInverse.hasFDerivAt
  have hB : HasDerivAt (fun t : ℝ ↦ B (F x + t • a)) (L.symm a) 0 := by
    change HasDerivAt (B ∘ fun t : ℝ ↦ F x + t • a) (L.symm a) 0
    exact hL.comp_hasDerivAt 0 (hasDerivAt_endpoint_line (F x) a)
  have hB0 : B (F x + (0 : ℝ) • a) = x := by
    rw [zero_smul, add_zero]
    exact hF.localInverse_apply_image
  have hd := hB.norm_sq.const_mul m
  rw [hB0] at hd
  have hh := hGauss (L.symm a)
  rw [L.apply_symm_apply] at hh
  convert hd using 1
  linear_combination 2 * hh

/-- At a minimal collision, the endpoints have equal radial parameter norm
and their terminal physical radial velocities are opposite. The asserted
weighted pairings are exactly the Gauss lemma at the two preimages. -/
theorem first_collision_radial_tangents_opposite
    {M : Type*} {E : ℂ → M} {F : ℂ → ℂ} {x y : ℂ}
    {m n R : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hxR : ‖x‖ < R) (hyR : ‖y‖ < R) (hxy : x ≠ y) (hFxy : F x = F y)
    (hSame : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), F p.1 = F p.2 → E p.1 = E p.2)
    (hMin : ∀ a b : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R → a ≠ b → E a = E b →
      max ‖x‖ ‖y‖ ≤ max ‖a‖ ‖b‖)
    {L₁ L₂ : ℂ ≃L[ℝ] ℂ}
    (hDF₁ : HasStrictFDerivAt F (L₁ : ℂ →L[ℝ] ℂ) x)
    (hDF₂ : HasStrictFDerivAt F (L₂ : ℂ →L[ℝ] ℂ) y)
    (hGauss₁ : ∀ u : ℂ, n * ⟪L₁ x, L₁ u⟫_ℝ = m * ⟪x, u⟫_ℝ)
    (hGauss₂ : ∀ u : ℂ, n * ⟪L₂ y, L₂ u⟫_ℝ = m * ⟪y, u⟫_ℝ) :
    ‖x‖ = ‖y‖ ∧ L₂ y = -(L₁ x) := by
  by_contra hBad
  let v := L₁ x
  let u := L₂ y
  let q := F x
  let g₁ := hDF₁.localInverse F L₁ x
  let g₂ := hDF₂.localInverse F L₂ y
  have hg₁ : g₁ q = x := hDF₁.localInverse_apply_image
  have hg₂ : g₂ q = y := by
    change g₂ (F x) = y
    rw [hFxy]
    exact hDF₂.localInverse_apply_image
  have hSquare₁ : n * ‖v‖ ^ 2 = m * ‖x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq, v] using hGauss₁ x
  have hSquare₂ : n * ‖u‖ ^ 2 = m * ‖y‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq, u] using hGauss₂ y
  obtain ⟨a, ha₁, ha₂⟩ : ∃ a : ℂ, (‖y‖ ≤ ‖x‖ → ⟪v, a⟫_ℝ < 0) ∧
      (‖x‖ ≤ ‖y‖ → ⟪u, a⟫_ℝ < 0) := by
    rcases lt_trichotomy ‖x‖ ‖y‖ with hLt | hEq | hGt
    · have hy : y ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg x).trans_lt hLt).ne'
      have hu : u ≠ 0 := fun h ↦ hy (L₂.injective (h.trans L₂.map_zero.symm))
      refine ⟨-u, fun h ↦ False.elim (hLt.not_ge h), fun _ ↦ ?_⟩
      rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_lt_zero]
      exact sq_pos_of_pos (norm_pos_iff.mpr hu)
    · have hvu : ‖v‖ = ‖u‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        apply mul_left_cancel₀ hn.ne'
        rw [hSquare₁, hSquare₂, hEq]
      obtain ⟨a, h1, h2⟩ := exists_simultaneous_negative_pairing hvu
        (fun h ↦ hBad ⟨hEq, h⟩)
      exact ⟨a, fun _ ↦ h1, fun _ ↦ h2⟩
    · have hx : x ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg y).trans_lt hGt).ne'
      have hv : v ≠ 0 := fun h ↦ hx (L₁.injective (h.trans L₁.map_zero.symm))
      refine ⟨-v, fun _ ↦ ?_, fun h ↦ False.elim (hGt.not_ge h)⟩
      rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_lt_zero]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  let z (t : ℝ) := q + t • a
  let B₁ (t : ℝ) := g₁ (z t)
  let B₂ (t : ℝ) := g₂ (z t)
  let P := max ‖x‖ ‖y‖
  let r₁ (t : ℝ) := m * ‖B₁ t‖ ^ 2
  let r₂ (t : ℝ) := m * ‖B₂ t‖ ^ 2
  have hz₀ : z 0 = q := by simp [z]
  have hB₁ : B₁ 0 = x := by dsimp only [B₁]; rw [hz₀, hg₁]
  have hB₂ : B₂ 0 = y := by dsimp only [B₂]; rw [hz₀, hg₂]
  have hd₁ : HasDerivAt r₁ (2 * n * ⟪v, a⟫_ℝ) 0 :=
    hasDerivAt_inverse_radial_energy hDF₁ hGauss₁ a
  have hd₂ : HasDerivAt r₂ (2 * n * ⟪u, a⟫_ℝ) 0 := by
    simpa only [r₂, B₂, z, q, ← hFxy] using hasDerivAt_inverse_radial_energy hDF₂ hGauss₂ a
  have hP0 : 0 ≤ P := (norm_nonneg x).trans (le_max_left _ _)
  have hThreshold₁ : r₁ 0 ≤ m * P ^ 2 := by
    change m * ‖B₁ 0‖ ^ 2 ≤ _
    rw [hB₁]
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hP0).mpr (le_max_left _ _)) hm.le
  have hThreshold₂ : r₂ 0 ≤ m * P ^ 2 := by
    change m * ‖B₂ 0‖ ^ 2 ≤ _
    rw [hB₂]
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hP0).mpr (le_max_right _ _)) hm.le
  have hShrink₁ := eventually_lt_threshold_of_deriv_neg_at_threshold hd₁ hThreshold₁ (fun H ↦ by
    change m * ‖B₁ 0‖ ^ 2 = m * P ^ 2 at H
    rw [hB₁] at H
    have H' := (sq_eq_sq₀ (norm_nonneg x) hP0).mp (mul_left_cancel₀ hm.ne' H)
    exact mul_neg_of_pos_of_neg (by positivity) (ha₁ (H' ▸ le_max_right ‖x‖ ‖y‖)))
  have hShrink₂ := eventually_lt_threshold_of_deriv_neg_at_threshold hd₂ hThreshold₂ (fun H ↦ by
    change m * ‖B₂ 0‖ ^ 2 = m * P ^ 2 at H
    rw [hB₂] at H
    have H' := (sq_eq_sq₀ (norm_nonneg y) hP0).mp (mul_left_cancel₀ hm.ne' H)
    exact mul_neg_of_pos_of_neg (by positivity) (ha₂ (H' ▸ le_max_left ‖x‖ ‖y‖)))
  have hzC : ContinuousAt z 0 := (hasDerivAt_endpoint_line q a).continuousAt
  have hzT : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 q) := hz₀ ▸ hzC.continuousWithinAt
  have hBranch₁ : Tendsto B₁ (𝓝[>] (0 : ℝ)) (𝓝 x) :=
    hg₁ ▸ hDF₁.localInverse_continuousAt.tendsto.comp hzT
  have hG₂c : ContinuousAt g₂ q := by
    change ContinuousAt g₂ (F x)
    rw [hFxy]
    exact hDF₂.localInverse_continuousAt
  have hBranch₂ : Tendsto B₂ (𝓝[>] (0 : ℝ)) (𝓝 y) :=
    hg₂ ▸ hG₂c.tendsto.comp hzT
  have hPair : Tendsto (fun t ↦ (B₁ t, B₂ t)) (𝓝[>] (0 : ℝ)) (𝓝 (x, y)) :=
    hBranch₁.prodMk_nhds hBranch₂
  have hEq₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (B₁ t) = z t :=
    hzT.eventually hDF₁.eventually_right_inverse
  have hInv₂ : ∀ᶠ q' in 𝓝 q, F (g₂ q') = q' := by
    change ∀ᶠ q' in 𝓝 (F x), F (g₂ q') = q'
    rw [hFxy]
    exact hDF₂.eventually_right_inverse
  have hEq₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (B₂ t) = z t := hzT.eventually hInv₂
  have hNe : ∀ᶠ t in 𝓝[>] (0 : ℝ), B₁ t ≠ B₂ t :=
    hPair.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
      (show (x, y) ∈ {p : ℂ × ℂ | p.1 ≠ p.2} from hxy))
  have hNear := hPair.eventually hSame
  have hP : P < R := max_lt_iff.mpr ⟨hxR, hyR⟩
  have hContra : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hShrink₁, hShrink₂, hEq₁, hEq₂, hNe, hNear] with t h1 h2 he1 he2 hxy hsame
    have hs1 : ‖B₁ t‖ ^ 2 < P ^ 2 := lt_of_mul_lt_mul_left h1 hm.le
    have hs2 : ‖B₂ t‖ ^ 2 < P ^ 2 := lt_of_mul_lt_mul_left h2 hm.le
    have hlt1 := (sq_lt_sq₀ (norm_nonneg (B₁ t)) hP0).mp hs1
    have hlt2 := (sq_lt_sq₀ (norm_nonneg (B₂ t)) hP0).mp hs2
    exact (max_lt_iff.mpr ⟨hlt1, hlt2⟩).not_ge
      (hMin (B₁ t) (B₂ t) (hlt1.trans hP).le (hlt2.trans hP).le hxy
        (hsame (he1.trans he2.symm)))
  obtain ⟨_, hFalse⟩ := hContra.exists
  exact hFalse

end WP.V5.Geometry.ConformalNormal.VolumeInjectivity
