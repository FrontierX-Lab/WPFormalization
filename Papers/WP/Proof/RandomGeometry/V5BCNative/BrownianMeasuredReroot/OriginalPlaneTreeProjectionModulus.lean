import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeModulusRate
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLimitModulus

/-! Uniform comparison of all small distances with the quotient metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set
open scoped NNReal unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding Mark

abbrev proj (w : Boltzmann.Triple) := finiteCodeProjection 1 (head w.1.1) (head w.1.2)

theorem ae_projection_modulus {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}
    (hφ : Tendsto φ atTop atTop) (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {b : ℝ} (hb : 1 / 2 < b) :
    ∀ᵐ w ∂μ.toMeasure,
      (∀ x y z : I, w.2 (x, z) ≤ w.2 (x, y) + w.2 (y, z)) →
      (∀ x y : I, w.2 (x, y) ≤ dist (proj w x) (proj w y)) →
      (∀ s t : I, ∀ B : ℝ, w.2 (s, t) < B →
        ∀ r > 0, SmallChain (proj w) {x | w.2 (s, x) < B} r s t) →
      ∀ᶠ j : ℕ in atTop, ∀ s t : I, w.2 (s, t) ≤ 1 / (64 * (2 : ℝ) ^ j) →
        dist (proj w s) (proj w t) ≤ b ^ j := by
  obtain ⟨a, ha, ha'⟩ := exists_between (show 1 < 2 * b by linarith)
  have hD : 16 < 16 * a := by linarith
  have hD' : 0 < 16 * a := by linarith
  obtain ⟨β, hp, hp', hp''⟩ := choose_exponent hD
  filter_upwards [ae_triple_holder hφ hμ hp hp', Boltzmann.ae_ball_volume hφ hμ] with w hK hvol
  obtain ⟨K, hK⟩ := hK
  intro htri hupper hchain
  filter_upwards [holder_scale hD' hp'' hK, hvol, volume_scale ha ha'] with j hmod hmass hrate
  intro s t hst
  let δ := 1 / (16 * a) ^ j
  let r := 1 / (32 * (2 : ℝ) ^ j)
  have hr : 0 < r := by unfold r; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith))
  have hr' : r + r = Boltzmann.ballRadius j := by
    unfold r Boltzmann.ballRadius
    ring
  have hst' : w.2 (s, t) < r := hst.trans_lt (by
    unfold r
    apply one_div_lt_one_div_of_lt (by positivity)
    gcongr
    norm_num)
  refine le_trans ?_ hrate
  refine le_trans (b := 3 * ((volume : Measure I).real
    {u | w.2 (s, u) < Boltzmann.ballRadius j} / δ + 1) * r) ?_ ?_
  · apply dist_le_of_chain_volume (hchain s t r hst' r hr) hr
      (continuous_finiteCodeProjection 1 _ _ (head w.1.2).continuous).measurable hδ
      (fun y _ => projection_volume_lower (head w.1.1) hr hδ hδ' hmod y)
    intro y hy u hu
    change w.2 (s, y) < r at hy
    change dist (proj w u) (proj w y) < r at hu
    rw [dist_comm] at hu
    change w.2 (s, u) < Boltzmann.ballRadius j
    rw [← hr']
    exact (htri s y u).trans_lt (add_lt_add hy ((hupper y u).trans_lt hu))
  · change _ ≤ 3 * (Boltzmann.ballVolume j / δ + 1) * r
    gcongr
    exact hmass s

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
