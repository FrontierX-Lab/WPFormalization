import Papers.WP.Proof.Analysis.Painleve.CCH.PairComplexValue

/-! Analytic identification from the nontrivial positive real interval supplied
by actual Volterra uniqueness. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric Filter
open scoped Topology

lemma pairDomain_eqOn_of_real_interval {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hδρ : δ < ρ / 2)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Complex.slitPlane ∩ ball (0 : ℂ) ρ))
    (hg : AnalyticOnNhd ℂ g (Complex.slitPlane ∩ ball (0 : ℂ) ρ))
    (heq : ∀ x ∈ Icc (ρ - δ) ρ, f (x : ℂ) = g (x : ℂ)) :
    EqOn f g (Complex.slitPlane ∩ ball (0 : ℂ) ρ) := by
  let a : ℝ := ρ - δ / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have haρ : a < ρ := by dsimp [a]; linarith
  have ham : (a : ℂ) ∈ Complex.slitPlane ∩ ball (0 : ℂ) ρ := by
    refine ⟨Complex.ofReal_mem_slitPlane.mpr ha, ?_⟩
    simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] using haρ
  apply hf.eqOn_of_preconnected_of_mem_closure hg (pair_local_domain_preconnected hρ) ham
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t : ℝ := min (δ / 4) (ε / 2)
  have ht : 0 < t := lt_min (by positivity) (half_pos hε)
  have htd : t ≤ δ / 4 := min_le_left _ _
  have hte : t < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨((a + t : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · apply heq
    dsimp [a]
    constructor <;> linarith
  · simp only [mem_singleton_iff]
    intro he
    have := Complex.ofReal_injective he
    linarith
  · simpa only [dist_eq_norm, ← Complex.ofReal_sub, sub_add_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos ht] using hte

end WP.Analysis.PainleveBorel
