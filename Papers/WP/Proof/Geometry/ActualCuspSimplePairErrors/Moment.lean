import Papers.WP.Proof.Geometry.ActualCuspSimplePairErrors.Disjoint

/-! Genuine finite second moments for the actual full bounded physical
simple catalogue, at every genus once the cusp count is at least three. -/
noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators ENNReal
universe u v w z
namespace WP.V5.SimplePairErrors
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.External.HyperbolicPacking
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.IntersectingPairs WP.V5.Stage1.RegularizedHeat.HeatExpectation
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include MI in
theorem actual_disjoint_pair_integrable_large_cusp {g n : ℕ} (hn : 3 ≤ n)
    (L : ℝ) (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (C : ℝ)
    (hbound : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F x| ≤ C) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      selectedSum H X L (Disjoint H T) F) (wpProbability G g n) := by
  have hst : WP.Stable g n := by unfold WP.Stable; omega
  have hm := disjointSum_measurable H T MI (g:=g) (n:=n) L
    (fun x => ENNReal.ofReal (F x)) (ENNReal.measurable_ofReal.comp hF)
  have he := disjoint_pair_wp_lintegral_large_cusp H T MI (g:=g) hn L
    (fun x => ENNReal.ofReal (F x)) (ENNReal.measurable_ofReal.comp hF)
  have hfinite : (∫⁻ X : G.Moduli g n (fun _ => 0),
      selectedSum H X L (Disjoint H T) (fun x => ENNReal.ofReal (F x))
        ∂G.wpMeasure g n (fun _ => 0)) ≠ ⊤ := by
    rw [he]
    apply ENNReal.sum_ne_top.mpr
    intro o _
    rw [actual_cut_orthant_ofReal (T.cut o) (T.cut_stable o) L F hF hF0 C hbound]
    apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
    unfold MulticurveTopology.coefficient
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (T.cut o).orientationStabilizerIndex_pos.ne')
  have hpos : 0 < cuspVolume G g n :=
    WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hst (by omega)
  have hmass : G.wpMeasure g n (fun _ => 0) univ ≠ 0 := by
    intro hz
    have hc : cuspVolume G g n = 0 := by
      change (G.wpMeasure g n (fun _ => 0) univ).toReal = 0
      rw [hz,ENNReal.toReal_zero]
    exact hpos.ne' hc
  have hNN : (∫⁻ X : G.Moduli g n (fun _ => 0),
      selectedSum H X L (Disjoint H T) (fun x => ENNReal.ofReal (F x))
        ∂wpProbability G g n) ≠ ⊤ := by
    rw [wpProbability,lintegral_smul_measure,smul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hmass) hfinite
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hNN
  apply hi.congr
  exact Eventually.of_forall (fun X => selectedSum_ofReal_toReal H X L _ F hF0)

variable (A : AmbientRealization H) (AC : WP.External.ShortFillingGeometry.AmbientCurveCompatibility A T)
  (B : WP.V5.Local.Joint.SourceBundle A AC.complete_domain)

include B MI in
theorem actual_simple_square_eventually_integrable (gs ns : ℕ → ℕ)
    (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun i => (gs i : ℝ)/(ns i : ℝ)) atTop (𝓝 0))
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    ∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      (simpleSum H X L f)^2) (wpProbability G (gs i) (ns i)) := by
  have hdiag := actual_diagonal_cusp_second_scale H T MI gs ns hn hz L hL f hf C hbound
  have hinter := actual_intersecting_cusp_second_scale H T MI A AC B gs ns hn hz
    L hL f f hf hf C C hbound hbound
  filter_upwards [hdiag.1,hinter.1,hn.eventually_ge_atTop 3] with i hd hi hni
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hbound 0 ⟨le_rfl,hL⟩)
  have hb : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |f (x 0)*f (x 1)| ≤ C*C := by
    intro x hx
    rw [abs_mul]
    exact mul_le_mul (hbound _ ⟨hx.1 0,hx.2 0⟩) (hbound _ ⟨hx.1 1,hx.2 1⟩)
      (abs_nonneg _) hC
  have hdis := actual_disjoint_pair_integrable_large_cusp H T MI (g:=gs i) hni L
    (fun x => f (x 0)*f (x 1)) (by fun_prop)
    (fun x => mul_nonneg (hf0 _) (hf0 _)) (C*C) hb
  apply ((hd.add hdis).add hi).congr
  exact Eventually.of_forall (fun X => by
    have he := pairSum_eq_three H T X L (fun x => f (x 0)*f (x 1))
    rw [pairSum_product] at he
    simpa only [Pi.add_apply,pow_two,diagonalWeightSum,weightedSum] using he.symm)

end WP.V5.SimplePairErrors
