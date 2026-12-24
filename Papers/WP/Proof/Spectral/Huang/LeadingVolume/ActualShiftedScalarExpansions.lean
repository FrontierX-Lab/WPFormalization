import Papers.WP.Proof.Spectral.Huang.LeadingVolume.UnmarkedScalarShiftIdentities
import Papers.WP.Proof.HigherOrder.V5ActualMarkedScalarInputs
import Papers.WP.Proof.HigherOrder.V5ActualUnmarkedProfileInput
import Papers.WP.Proof.HigherOrder.V5UnmarkedCuspGevreyOne

/-! The actual local scalar factors, including the unmarked handle row,
inherit original single-factorial expansions from the numerical hierarchy. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder WP.Analysis Filter PowerSeries

/-- Both actual elementary volume ratios share the single linear marking
weight and the canonical finite hierarchy sums. -/
theorem actual_marked_scalar_expansions {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ C B M : ℝ, 0 < C ∧ 0 < B ∧ 0 ≤ M ∧ ∀ g p J : ℕ, 2 ≤ g → 1 ≤ p → 1 ≤ J →
      |4 * Real.pi^2 * (complexity g p : ℝ) * cuspVolume G g p / cuspVolume G g (p + 1) -
        ∑ j ∈ Finset.range J, cuspCoefficient P 0 p j / (complexity g p : ℝ)^j| +
      |cuspVolume G (g - 1) (p + 2) / cuspVolume G g p -
        ∑ j ∈ Finset.range J, genusCoefficient P 0 p j / (complexity g p : ℝ)^j| ≤
          C * B^J * ((p : ℝ) + M * J)^J / (complexity g p : ℝ)^J := by
  obtain ⟨C, B, M, hC, hB, hM, h⟩ := V5.actual_all_scalar_remainders_single_weight P
  refine ⟨C, B, M, hC, hB, hM, ?_⟩
  intro g p J hg hp hJ
  rw [show 4 * Real.pi^2 * (complexity g p : ℝ) * cuspVolume G g p /
      cuspVolume G g (p + 1) = cuspCorrection P g p 0 by
        rw [cuspCorrection_eq_cuspVolume_ratio G g p hg],
    ← genusCorrection_eq_cuspVolume_ratio G g p hg]
  exact h g p hp (by unfold Stable; omega) J hJ 0 ⟨le_rfl, y₀_pos.le⟩

private theorem marked_scalar_sequences (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    GevreyOneSequence (fun g => (complexity g p : ℝ))
      (fun g => cuspCorrection P g p 0) (formalCusp P 0 p) ∧
    GevreyOneSequence (fun g => (complexity g p : ℝ))
      (fun g => genusCorrection P g p 0) (formalGenus P 0 p) := by
  obtain ⟨C, B, M, hC, hB, hM, h⟩ := V5.actual_all_scalar_remainders_single_weight P
  let b := B * (((p : ℝ) + M) * Real.exp 1)
  have hb : 0 < b := by
    have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    dsimp [b]
    positivity
  have hbound (g K : ℕ) (hg : 2 ≤ g) :
      |cuspCorrection P g p 0 - inversePowerTruncation (formalCusp P 0 p) K (complexity g p)| +
      |genusCorrection P g p 0 - inversePowerTruncation (formalGenus P 0 p) K (complexity g p)| ≤
        C * b^(K+1) * ((K+1).factorial : ℝ) / (complexity g p : ℝ)^(K+1) := by
    have hs : Stable g p := by unfold Stable; omega
    have hMain := h g p hp hs (K+1) (by omega) 0 ⟨le_rfl,y₀_pos.le⟩
    simp only [inversePowerTruncation, formalCusp, formalGenus, PowerSeries.coeff_mk]
    apply hMain.trans
    have hw := Analysis.V5.fixed_marking_order_factorial_bound p M (Nat.cast_nonneg _) hM
      (K+1) (by omega)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity))
      (by positivity)).trans_eq ?_
    simp only [b, mul_pow]
    ring
  have hComp (g : ℕ) (hg : 2 ≤ g) : 0 < (complexity g p : ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold complexity; omega)
  exact ⟨⟨C, b, 1, 2, hC, hb, zero_lt_one, fun g hg =>
      ⟨hComp g hg, fun K _ => (le_add_of_nonneg_right (abs_nonneg _)).trans (hbound g K hg)⟩⟩,
    ⟨C, b, 1, 2, hC, hb, zero_lt_one, fun g hg =>
      ⟨hComp g hg, fun K _ => (le_add_of_nonneg_left (abs_nonneg _)).trans (hbound g K hg)⟩⟩⟩

private theorem sequence_predecessor (s f : ℕ → ℝ) (F : Series)
    (h : GevreyOneSequence s f F) :
    GevreyOneSequence (fun g => s (g - 1)) (fun g => f (g - 1)) F := by
  obtain ⟨C, B, c, N, hC, hB, hc, h⟩ := h
  exact ⟨C, B, c, N+1, hC, hB, hc, fun g hg => h (g-1) (by omega)⟩

/-- The actual closed elementary scalar factors also have single-factorial
expansions in the one-marked complexity scale. -/
theorem actual_unmarked_scalar_sequences {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) :
    GevreyOneSequence (fun g => (complexity g 1 : ℝ))
      (fun g => (4 * Real.pi^2 * (complexity g 0 : ℝ)) * cuspVolume G g 0 /
        cuspVolume G g 1) (complexityShift 1 (formalCusp P 0 0)) ∧
    GevreyOneSequence (fun g => (complexity g 1 : ℝ))
      (fun g => cuspVolume G (g - 1) 2 / cuspVolume G g 0)
      (formalGenus P 0 1 * complexityShift 1 (formalCusp P 0 2) *
        (complexityShift 1 (formalCusp P 0 0))⁻¹) := by
  obtain ⟨σ, C, B, M, _, hσ2, hC, hB, hM, hp⟩ := V5.actual_all_profile_remainders_small_weight P
  have h0 := V5.unmarked_cusp_shifted_gevrey_one_sequence_of_profile P σ C B M hσ2 hC hB hM hp
  have h1 := (marked_scalar_sequences P 1 (by omega)).2
  have h2 := sequence_predecessor _ _ _ (marked_scalar_sequences P 2 (by omega)).1
  let s : ℕ → ℝ := fun g => (complexity (g - 1) 2 : ℝ)
  have hs : Tendsto s atTop atTop := by
    apply (complexity_real_tendsto_atTop 2).comp
    exact tendsto_atTop_atTop.mpr fun n => ⟨n + 1, fun g hg => by omega⟩
  have h21 := GevreyOneSequence.shift _ _ hs _ h2 1
  have hScale : (fun g => s g + 1) =ᶠ[atTop] (fun g => (complexity g 1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
    change (complexity (g - 1) 2 : ℝ) + 1 = (complexity g 1 : ℝ)
    exact_mod_cast (show complexity (g - 1) 2 + 1 = complexity g 1 by
      unfold complexity; omega)
  have h21' := GevreyOneSequence.congr_scale _ _ _ _ h21 hScale
  have ht := complexity_real_tendsto_atTop 1
  have h0i := GevreyOneSequence.inv_unit _ _ ht _ h0 (by simp)
  have hProd := GevreyOneSequence.mul _ _ _ ht _ _ (GevreyOneSequence.mul _ _ _ ht _ _ h1 h21') h0i
  constructor
  · apply GevreyOneSequence.congr _ _ _ _ h0
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
    exact cuspCorrection_eq_cuspVolume_ratio G g 0 hg
  · apply GevreyOneSequence.congr _ _ _ _ hProd
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with g hg
    rw [← div_eq_mul_inv, ← genusCorrection_zero_markings_closed_identity G g hg]
    exact genusCorrection_eq_cuspVolume_ratio G g 0 (by omega)

end WP.V5.Spectral.LeadingPantsVolumeProof
