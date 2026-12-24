import Papers.WP.Proof.Analysis.Painleve.CCH.StableFamilyRealTail

/-! The original universal CCH anti-Stokes parameter limit for actual
NativeSmall functions, with the parameter already fixed on the positive axis. -/
noncomputable section
namespace WP.Analysis.PainleveCCHActual
open Set Filter Complex
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel WP.Analysis.PainleveSectorStable
open WP.Analysis.PainleveNativeStable
open scoped Topology BoundedContinuousFunction

/-- The exact original CCHData.parameter_limit field, for the independently
constructed actual positive-axis stable parameter. -/
theorem parameter_limit : ∀ s h, NativeSmall s h →
    Tendsto (fun t : ℝ => sqrt (ray (sideSign s * Real.pi / 2) t) *
      exp (ray (sideSign s * Real.pi / 2) t) * h (ray (sideSign s * Real.pi / 2) t))
      atTop (𝓝 (actualRealStableParameter s h)) := by
  intro s h hn
  obtain ⟨R, hR, A, ga, gc, ⟨K, _, heq⟩, gL⟩ := exists_real_matched_stableFamily s h hn
  obtain ⟨H, hH, ha⟩ := hn.analytic (Real.pi / 8) (by positivity)
    (by linarith [Real.pi_pos])
  have hs := native_eq_selected_tail_of_real_tail s hR hH h (stableNativeCandidate A)
    ha ga gc K heq
  have hsub : Tendsto (fun t : ↥(Ici R) =>
      sqrt (ray (sideSign s * Real.pi / 2) t) * exp (ray (sideSign s * Real.pi / 2) t) *
        stableNativeCandidate A (ray (sideSign s * Real.pi / 2) t))
      atTop (𝓝 (actualRealStableParameter s h)) := by
    rw [atTop_Ici_eq R]
    exact gL
  have hfull := (tendsto_comp_val_Ici_atTop (a := R)
    (f := fun t : ℝ => sqrt (ray (sideSign s * Real.pi / 2) t) *
      exp (ray (sideSign s * Real.pi / 2) t) *
        stableNativeCandidate A (ray (sideSign s * Real.pi / 2) t))).mp hsub
  apply hfull.congr'
  filter_upwards [eventually_gt_atTop (max R H)] with t ht
  rw [hs t ht]

end WP.Analysis.PainleveCCHActual
