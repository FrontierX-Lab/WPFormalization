import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.NonseparatingWeightedExpectation

/-! The COMPLETE actual nonseparating contribution divided by n vanishes
uniformly over every eventual genus>=2 sequence. Unbounded nonnegative
physical tests are allowed when their ordinary length Jacobian is finite. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
open WP WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar.Weighted

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include MI

theorem all_genus_cusp_normalized_nonseparating_nn_vanishes (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (R : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hJac : (∫⁻ t in Icc (0 : ℝ) R, f t * ENNReal.ofReal t) ≠ ⊤) :
    Tendsto (fun j => (ENNReal.ofReal (ns j : ℝ))⁻¹ *
      (∫⁻ X : G.Moduli (gs j) (ns j) (fun _ => 0),
        WP.V5.Stage1.NonseparatingMean.curveSum T X R f ∂wpProbability G (gs j) (ns j)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, N, _, hb⟩ := all_genus_nonseparating_weighted_nn_upper T MI R
  let J := ∫⁻ t in Icc (0 : ℝ) R, f t * ENNReal.ofReal t
  have ht := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C * J)
    (ENNReal.tendsto_inv_nat_nhds_zero.comp hn)
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJac))
  simp only [zero_mul] at ht
  have ht' : Tendsto (fun j => (ENNReal.ofReal (ns j : ℝ))⁻¹ * (ENNReal.ofReal C * J))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_natCast, Function.comp_apply] using ht
  have hzero : ∀ᶠ j in atTop, (0 : ℝ≥0∞) ≤ (ENNReal.ofReal (ns j : ℝ))⁻¹ *
      (∫⁻ X : G.Moduli (gs j) (ns j) (fun _ => 0),
        WP.V5.Stage1.NonseparatingMean.curveSum T X R f ∂wpProbability G (gs j) (ns j)) :=
    Eventually.of_forall (fun _ => bot_le)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' hzero
  filter_upwards [hgp, hn.eventually_ge_atTop N] with j hj hnj
  exact mul_le_mul' le_rfl (hb (gs j) hj (ns j) hnj R le_rfl f hf)

end WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
