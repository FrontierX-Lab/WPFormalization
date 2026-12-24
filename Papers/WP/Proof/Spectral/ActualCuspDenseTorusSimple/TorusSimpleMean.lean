import Papers.WP.Proof.Spectral.ActualCuspDenseTorusSimple.TorusNonseparatingMean
import Papers.WP.Proof.Geometry.SimpleSmallWaist.SimpleWeights

/-! Actual torus simple first means: the positive-genus separating class is
empty, the entire nonseparating term vanishes, and the full planar density remains. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseTorusSimple
open WP WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
open WP.V5.Stage1.RegularizedHeat.CuspDenseTorus

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)

lemma torus_positive_separating_nn_zero {n : ℕ}
    (X : G.Moduli 1 n (fun _ => 0)) (R : ℝ) (f : ℝ → ℝ≥0∞) :
    WP.V5.Stage1.PositiveSeparatingMean.curveSum T X R f = 0 := by
  let torusPositiveSeparatingEmpty : IsEmpty (PrimitiveSeparatingOrbit T 1 n) := ⟨by
    intro o
    have hp := primitiveSeparatingOrbit_genus_positive T o
    have hl := primitiveSeparatingOrbit_genus_lt T o
    omega⟩
  rw [WP.V5.Stage1.PositiveSeparatingMean.curveSum_eq_orbitSum T]
  simp

include MI in
theorem torus_cusp_normalized_nonseparating_nn_vanishes
    (R : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hJac : (∫⁻ t in Icc (0 : ℝ) R, f t * ENNReal.ofReal t) ≠ ⊤) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal (n : ℝ))⁻¹ *
      (∫⁻ X : G.Moduli 1 n (fun _ => 0),
        WP.V5.Stage1.NonseparatingMean.curveSum T X R f ∂wpProbability G 1 n))
      atTop (𝓝 0) := by
  obtain ⟨C, _, N, _, hb⟩ := torus_nonseparating_weighted_nn_upper T MI R
  let J := ∫⁻ t in Icc (0 : ℝ) R, f t * ENNReal.ofReal t
  have ht := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C * J)
    ENNReal.tendsto_inv_nat_nhds_zero
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJac))
  simp only [zero_mul] at ht
  have ht' : Tendsto (fun n : ℕ => (ENNReal.ofReal (n : ℝ))⁻¹ * (ENNReal.ofReal C * J))
      atTop (𝓝 0) := by simpa only [ENNReal.ofReal_natCast] using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall (fun _ => bot_le))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact mul_le_mul' le_rfl (hb n hn R le_rfl f hf)

include T MI in
theorem torus_nonnegative_simple_nn_mean
    (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal (n : ℝ))⁻¹ *
      (∫⁻ X : G.Moduli 1 n (fun _ => 0), simpleSum H X R
        (fun t => ENNReal.ofReal (f t)) ∂wpProbability G 1 n)) atTop
      (𝓝 (ENNReal.ofReal (∫ t in Icc (0 : ℝ) R,
        f t * t * criticalPlanarDensity P G t))) := by
  let F (t : ℝ) := ENNReal.ofReal (f t)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hf
  have hJ : (∫⁻ t in Icc (0 : ℝ) R, F t * ENNReal.ofReal t) ≠ ⊤ := by
    have hp : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) R)] (fun t => f t * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (hf0 t) ht.1
    have h := (lintegral_ofReal_ne_top_iff_integrable hJac.aestronglyMeasurable hp).mpr hJac
    simpa only [F, ENNReal.ofReal_mul (hf0 _)] using h
  have hp := fixed_positive_genus_planar_nn_mean H T MI 1 (by norm_num) R hR f hf hf0 hJac
  have hN := torus_cusp_normalized_nonseparating_nn_vanishes H T MI R F hF hJ
  have ht := hp.add hN
  simp only [add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun n => by
    simp_rw [simpleSum_eq_three H T (by norm_num : 1 ≤ 1),
      torus_positive_separating_nn_zero H T]
    simp only [add_zero]
    have hmP := planarSum_measurable H T MI (g := 1) (n := n) (by norm_num) R F hF
    have hpn := lintegral_add_left (μ := wpProbability G 1 n) hmP
      (fun X => WP.V5.Stage1.NonseparatingMean.curveSum T X R F)
    dsimp only [F] at hpn ⊢
    rw [hpn]
    ring)

include T MI in
theorem torus_nonnegative_simple_real_mean (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    Tendsto (fun j : ℕ => (∫ X : G.Moduli 1 j (fun _ => 0), simpleSum H X R f
      ∂wpProbability G 1 j) / (j : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t)) := by
  have ht := torus_nonnegative_simple_nn_mean H T MI R hR f hf hf0 hJac
  have hlim : 0 ≤ ∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (hf0 t) ht.1) (critical_planar_density_nonneg P G t ht.1)
  have hr := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
  rw [ENNReal.toReal_ofReal hlim] at hr
  apply hr.congr'
  apply Eventually.of_forall
  intro j
  have hreal : (∫ X : G.Moduli 1 j (fun _ => 0), simpleSum H X R f
      ∂wpProbability G 1 j) =
      (∫⁻ X : G.Moduli 1 j (fun _ => 0), simpleSum H X R
        (fun t => ENNReal.ofReal (f t)) ∂wpProbability G 1 j).toReal := by
    have he := integral_toReal (μ := wpProbability G 1 j)
      (simpleSum_nn_measurable H T MI (g := 1) (n := j) (by norm_num) R
        (fun t => ENNReal.ofReal (f t))
        (by simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp hf)).aemeasurable
      (Eventually.of_forall (fun X => lt_top_iff_ne_top.mpr (simpleSum_ofReal_ne_top H X R f)))
    rw [← he]
    apply integral_congr_ae
    exact Eventually.of_forall (fun X => (simpleSum_ofReal_toReal H X R f hf0).symm)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Nat.cast_nonneg _), ← hreal]
  ring

include T MI in
theorem torus_nonnegative_simple_eventually_integrable (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    ∀ᶠ j : ℕ in atTop, Integrable (fun X : G.Moduli 1 j (fun _ => 0) =>
      simpleSum H X R f) (wpProbability G 1 j) := by
  have ht := torus_nonnegative_simple_nn_mean H T MI R hR f hf hf0 hJac
  have he := ht.eventually (eventually_lt_nhds ENNReal.ofReal_lt_top)
  filter_upwards [he] with j hfin
  have hNN : (∫⁻ X : G.Moduli 1 j (fun _ => 0),
      simpleSum H X R (fun t => ENNReal.ofReal (f t)) ∂wpProbability G 1 j) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hfin
    exact lt_irrefl _ hfin
  have hm : AEMeasurable (fun X : G.Moduli 1 j (fun _ => 0) =>
      simpleSum H X R (fun t => ENNReal.ofReal (f t))) (wpProbability G 1 j) :=
    (simpleSum_nn_measurable H T MI (g := 1) (n := j) (by norm_num) R
      (fun t => ENNReal.ofReal (f t))
      (by simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp hf)).aemeasurable
  apply (integrable_toReal_of_lintegral_ne_top hm hNN).congr
  exact Eventually.of_forall (fun X => simpleSum_ofReal_toReal H X R f hf0)

end WP.V5.Stage1.RegularizedHeat.CuspDenseTorusSimple
