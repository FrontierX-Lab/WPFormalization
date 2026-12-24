import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.NativePantsVolume

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
namespace WP.V5.Spectral.NativeFullAssembly
open WP WP.External WP.V5.Spectral.NativeQuadraticWaistProof MeasureTheory

/-- SAME actual0,3 WP measure, not an arbitrary normalized measure field. -/
theorem pants_wp_measure_univ {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    (L:Fin 3→ℝ) (hL:∀i,0≤L i) : G.wpMeasure 0 3 L Set.univ=1 := by
  have h := actual_pants_volume G L hL
  change (G.wpMeasure 0 3 L Set.univ).toReal=1 at h
  have hne : G.wpMeasure 0 3 L Set.univ≠⊤ :=
    (ENNReal.toReal_ne_zero.mp (by rw [h];norm_num)).2
  apply (ENNReal.toReal_eq_toReal_iff' hne ENNReal.one_ne_top).mp
  simpa only [ENNReal.toReal_one] using h

lemma pants_wp_probability {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    (L:Fin 3→ℝ) (hL:∀i,0≤L i) : IsProbabilityMeasure (G.wpMeasure 0 3 L) :=
  ⟨pants_wp_measure_univ G L hL⟩

end WP.V5.Spectral.NativeFullAssembly
