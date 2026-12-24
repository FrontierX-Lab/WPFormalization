import Papers.WP.Proof.Spectral.Huang.Envelope.FinitePositiveLower
import Papers.WP.Proof.Volumes.FixedGenusLogarithm
import Papers.WP.Proof.Volumes.ClosedVolumePositivity
import Papers.WP.Proof.Volumes.IndependentCuspLogarithm

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.EnvelopeProof
open WP Real Finset

/-- Actual factorial-normalized numerical volumes are positive at every cusp
count of every stable closed genus. The n=0 case uses the precise closed
kappa positivity input, not an asymptotic or a probability definition. -/
theorem normalized_volume_pos_all_cusps (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (n : ℕ) : 0 < normalizedVolume P g n := by
  unfold normalizedVolume
  exact div_pos (diagonal_volume_pos_from_closed_independent P g hg
    (WP.V5.Stage1.ShortTight.volumeModel_closed_pos P g hg) n) (by positivity)

/-- All cusp counts, including zero, at a fixed finite genus. The loss and
prefactor may depend on that fixed genus; the later finite-parameter proof
removes that dependence below the independent large-genus threshold. -/
theorem fixed_genus_all_cusp_lower (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    ∃ b k : ℝ, 0 < b ∧ 0 < k ∧ ∀ n : ℕ,
      b * exp (-k * (n : ℝ) * ((n : ℝ) + 1) / (2 * g)) ≤
        normalizedVolume P g n := by
  obtain ⟨C, hC, N, hN⟩ := WP.FixedGenus.fixed_genus_normalized_volume_logarithm_proved P g
  obtain ⟨b, a, hb, ha, hbound⟩ := gaussian_lower_of_logarithm
    (normalizedVolume P g) (log (2 * xCritical))
    (normalized_volume_pos_all_cusps P g hg)
    ⟨C, hC, N, fun n hn => hN n hn (by unfold Stable; omega)⟩
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  refine ⟨b, 2 * g * a, hb, by positivity, ?_⟩
  intro n
  convert hbound n using 1
  congr 2
  field_simp [hg0.ne']

/-- The finite closed-genus prefix has a strictly positive lower baseline.
The minimum is taken over actual positive normalized volumes, not ratios with
an unverified sign and not upper finite-prefix maxima. -/
theorem finite_closed_genus_lower (P : PsiTheory) (M : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ g : ℕ, 2 ≤ g → g ≤ M →
      b ≤ normalizedVolume P g 0 := by
  obtain ⟨b, hb, h⟩ := finite_positive_lower (Icc 2 M)
    (fun g => normalizedVolume P g 0)
    (fun g hg => normalized_volume_pos_all_cusps P g (mem_Icc.mp hg).1 0)
  exact ⟨b, hb, fun g hg hM => h g (mem_Icc.mpr ⟨hg,hM⟩)⟩

/-- One common pair for every cusp count at every genus in a finite range. -/
theorem finite_genus_all_cusp_lower (P : PsiTheory) (M : ℕ) :
    ∃ b k : ℝ, 0 < b ∧ 0 < k ∧ ∀ g : ℕ, 2 ≤ g → g < M → ∀ n : ℕ,
      b * exp (-k * (n : ℝ) * ((n : ℝ) + 1) / (2 * g)) ≤
        normalizedVolume P g n := by
  let Q : ℕ → ℕ → ℝ := fun g n => (n : ℝ) * ((n : ℝ) + 1) / (2 * g)
  obtain ⟨b,k,hb,hk,h⟩ := finite_uniform_exponential_lower (Ico 2 M)
    (normalizedVolume P) Q (fun g _ n => by dsimp [Q]; positivity)
    (by
      intro g hg
      obtain ⟨b,k,hb,hk,h⟩ := fixed_genus_all_cusp_lower P g (mem_Ico.mp hg).1
      refine ⟨b,k,hb,hk,?_⟩
      intro n
      convert h n using 1
      congr 2
      dsimp [Q]
      ring)
  refine ⟨b,k,hb,hk,?_⟩
  intro g hg hM n
  have hh := h g (mem_Ico.mpr ⟨hg,hM⟩) n
  convert hh using 1
  congr 2
  dsimp [Q]
  ring

end WP.V5.Spectral.EnvelopeProof
