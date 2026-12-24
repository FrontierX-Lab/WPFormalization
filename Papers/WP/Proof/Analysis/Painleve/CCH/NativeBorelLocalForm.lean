import Papers.WP.Proof.Analysis.Painleve.CCH.NativeBorelRadicalForm
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeBorelUnbounded
import Papers.WP.Proof.Analysis.Painleve.CCH.VanishingRadicalBound

/-! The original local square-root form, for the same actual slit Borel
function, including analytic full neighborhoods and normalized amplitude. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric Filter
open scoped Topology
open WP.External.PainleveAnalytic

lemma nativeBorel_radical_coefficient_ne_zero {ρ : ℝ} (hρ : 0 < ρ)
    {C β : ℂ → ℂ} (hC : AnalyticOnNhd ℂ C (ball (0 : ℂ) ρ))
    (hβ : AnalyticOnNhd ℂ β (ball (0 : ℂ) ρ))
    (he : ∀ z ∈ Complex.slitPlane ∩ ball (0 : ℂ) ρ,
      slitBorelH (1 - z) = (Complex.sqrt z)⁻¹ * C z + β z) : C 0 ≠ 0 := by
  intro hC0
  have hm : (0 : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hρ
  obtain ⟨M, ε, hε, hM⟩ := vanishingRadical_eventually_bounded
    (hC _ hm).differentiableAt (hβ _ hm).continuousAt hC0
  apply slitBorelH_not_eventually_bounded_left_one
  refine ⟨M, ?_⟩
  have hδ : 0 < min ε ρ := lt_min hε hρ
  filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) - min ε ρ < 1 by linarith)] with x hx
  have hx0 : 0 < 1 - x := sub_pos.mpr hx.2
  have hxe : 1 - x < ε := by have := min_le_left ε ρ; linarith [hx.1]
  have hxρ : 1 - x < ρ := by have := min_le_right ε ρ; linarith [hx.1]
  have hxm : ((1 - x : ℝ) : ℂ) ∈ Complex.slitPlane ∩ ball (0 : ℂ) ρ := by
    refine ⟨Complex.ofReal_mem_slitPlane.mpr hx0, ?_⟩
    simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] using hxρ
  have heq := he _ hxm
  have harg : (1 : ℂ) - ((1 - x : ℝ) : ℂ) = (x : ℂ) := by push_cast; ring
  rw [harg] at heq
  rw [heq]
  exact hM (1 - x) hx0 hxe

/-- Exact original `CCHData` local-form requirements, specialized only to the
actually constructed Borel function. The Stokes amplitude is proved nonzero. -/
theorem slitBorelH_original_local_form :
    ∃ S : ℂ, ∃ α β : ℂ → ℂ, ∃ r : ℝ,
      0 < r ∧ r < 1 / 4 ∧
      AnalyticOnNhd ℂ α (closedBall (1 : ℂ) (2 * r)) ∧
      AnalyticOnNhd ℂ β (closedBall (1 : ℂ) (2 * r)) ∧
      α 1 = 1 ∧ S ≠ 0 ∧
      ∀ z ∈ ball (1 : ℂ) (2 * r), z ∈ borelSlit →
        slitBorelH z = S * (Complex.sqrt (1 - z))⁻¹ * α z + β z := by
  obtain ⟨ρ, hρ, hρq, C, β₀, hC, hβ, he⟩ := exists_nativeBorel_radical_form
  have hC0 := nativeBorel_radical_coefficient_ne_zero hρ hC hβ he
  let r : ℝ := ρ / 8
  let α : ℂ → ℂ := fun z => C (1 - z) / C 0
  let β : ℂ → ℂ := fun z => β₀ (1 - z)
  have hm (z : ℂ) (hz : z ∈ closedBall (1 : ℂ) (2 * r)) : 1 - z ∈ ball (0 : ℂ) ρ := by
    have hh : ‖z - 1‖ ≤ 2 * r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    rw [mem_ball, dist_zero_right, norm_sub_rev]
    dsimp [r] at hh
    linarith
  have hα : AnalyticOnNhd ℂ α (closedBall (1 : ℂ) (2 * r)) := by
    intro z hz
    exact ((hC _ (hm z hz)).comp (analyticAt_const.sub analyticAt_id)).div_const
  have hβ' : AnalyticOnNhd ℂ β (closedBall (1 : ℂ) (2 * r)) := by
    intro z hz
    exact (hβ _ (hm z hz)).comp (analyticAt_const.sub analyticAt_id)
  refine ⟨C 0, α, β, r, by dsimp [r]; positivity, by dsimp [r]; linarith,
    hα, hβ', ?_, hC0, ?_⟩
  · simp only [α, sub_self, div_self hC0]
  · intro z hz hs
    have hzlocal : 1 - z ∈ Complex.slitPlane ∩ ball (0 : ℂ) ρ := by
      apply pair_borelSlit_mem_local_domain (by linarith : ρ ≤ 1) (hm z (ball_subset_closedBall hz))
      simpa only [sub_sub_cancel] using hs
    have hf := he _ hzlocal
    rw [sub_sub_cancel] at hf
    rw [hf]
    dsimp only [α, β]
    field_simp

end WP.Analysis.PainleveBorel
