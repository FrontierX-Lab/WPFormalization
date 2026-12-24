import Papers.WP.Proof.Spectral.Huang.Envelope.FixedGenusEnvelope
import Papers.WP.Proof.Spectral.Huang.Volumes.RetainedThetaVolume

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.EnvelopeProof
open WP Real

/-- Normalize the existing all-cusp large-genus envelope without changing its
factorial index or its retained exponential. -/
theorem large_genus_normalized_lower (P : PsiTheory) :
    ∃ b k : ℝ, 0 < b ∧ 0 < k ∧ ∃ M : ℕ, 2 ≤ M ∧
      ∀ g ≥ M, ∀ n : ℕ,
        b / sqrt (g : ℝ) * exp (-k * (n : ℝ) * ((n : ℝ) + 1) / (2 * g)) ≤
          normalizedVolume P g n := by
  obtain ⟨b,k,hb,hk,M,hM,h⟩ := WP.V5.Stage1.RetainedTheta.volumeModel_retained_exponential P
  refine ⟨b,k,hb,hk,M,hM,?_⟩
  intro g hg n
  unfold normalizedVolume
  apply (le_div_iff₀ (by positivity :
    (0 : ℝ) < ((2*g+n-3).factorial : ℝ) * (4*Real.pi^2)^(2*g+n-3))).mpr
  convert h g hg n using 1
  ring

/-- The full all-genus/all-cusp lower envelope. The missing finite genera
are supplied by actual positivity and fixed-genus logarithmic estimates;
there is no cusp restriction and no lower-bound specification premise. -/
theorem all_genus_normalized_lower (P : PsiTheory) :
    ∃ b k : ℝ, 0 < b ∧ 0 < k ∧ ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ,
      b / sqrt (g : ℝ) * exp (-k * (n : ℝ) * ((n : ℝ) + 1) / (2 * g)) ≤
        normalizedVolume P g n := by
  obtain ⟨b₀,k₀,hb₀,hk₀,M,_hM,hlarge⟩ := large_genus_normalized_lower P
  obtain ⟨b₁,k₁,hb₁,hk₁,hfinite⟩ := finite_genus_all_cusp_lower P M
  let b := min b₀ b₁
  let k := max k₀ k₁
  have hb : 0 < b := lt_min hb₀ hb₁
  have hk : 0 < k := hk₀.trans_le (le_max_left _ _)
  refine ⟨b,k,hb,hk,?_⟩
  intro g hg n
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hsq1 : (1 : ℝ) ≤ sqrt (g : ℝ) := by
    simpa only [sqrt_one] using sqrt_le_sqrt hg1
  have hsq : 0 < sqrt (g : ℝ) := lt_of_lt_of_le zero_lt_one hsq1
  let q : ℝ := (n : ℝ) * ((n : ℝ) + 1) / (2 * g)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have he (a : ℝ) : -a * q = -a * (n : ℝ) * ((n : ℝ) + 1) / (2 * g) := by
    dsimp [q]
    ring
  rw [← he k]
  by_cases hgM : M ≤ g
  · have hbsmall : b / sqrt (g : ℝ) ≤ b₀ / sqrt (g : ℝ) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hsq.le
    have hmono := exponential_lower_mono (div_nonneg hb.le hsq.le) hbsmall
      (le_max_left k₀ k₁) hq
    exact hmono.trans (by simpa only [he] using hlarge g hgM n)
  · have hbb : b / sqrt (g : ℝ) ≤ b₁ := by
      apply le_trans _ (min_le_right b₀ b₁)
      exact (div_le_iff₀ hsq).mpr (le_mul_of_one_le_right hb.le hsq1)
    have hmono := exponential_lower_mono (div_nonneg hb.le hsq.le) hbb
      (le_max_right k₀ k₁) hq
    exact hmono.trans (by simpa only [he] using hfinite g hg (by omega) n)

/-- Exact physical factorial normalization of the complete lower envelope. -/
theorem volumeModel_full_lower (P : PsiTheory) :
    ∃ b k : ℝ, 0 < b ∧ 0 < k ∧ ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ,
      b * (4*Real.pi^2)^(2*g+n-3) * ((2*g+n-3).factorial : ℝ) / sqrt (g : ℝ) *
        exp (-k * (n : ℝ) * ((n : ℝ) + 1) / (2 * g)) ≤ volumeModel P g n := by
  obtain ⟨b,k,hb,hk,h⟩ := all_genus_normalized_lower P
  refine ⟨b,k,hb,hk,?_⟩
  intro g hg n
  have hh := h g hg n
  unfold normalizedVolume at hh
  have hh' := (le_div_iff₀ (by positivity :
    (0 : ℝ) < ((2*g+n-3).factorial : ℝ) * (4*Real.pi^2)^(2*g+n-3))).mp hh
  convert hh' using 1
  ring

end WP.V5.Spectral.EnvelopeProof
