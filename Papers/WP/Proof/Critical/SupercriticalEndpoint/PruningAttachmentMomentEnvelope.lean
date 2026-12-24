import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentScale
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningHighRetainedLeaf
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNestedRootCenter
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRootCenteringDisjoint

/-! A measured majorant for the original Q.7 attachment norm. -/

noncomputable section
set_option autoImplicit false

universe u v w z
open MeasureTheory Filter
open scoped ENNReal Topology

namespace WP.V5.Stage1.PruningAttachment

open WP.External WP.V5.DenseGeometry
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Stage1.PruningRootCenteringDisjoint

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)

/-- The actual WP pair statistics with a common absolute trace factor.
No independence or conditional cap law is needed for their sum. -/
def pruningAttachmentEnvelope {g n : ℕ} (τ δ : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  64 * (allHighRetainedLeafStatistic T τ δ X + allHighRetainedAncestorStatistic T τ δ X +
    disjointRootCenteringStatistic T τ δ X + allNestedRootCenterStatistic T true τ δ X +
    allNestedRootCenterStatistic T false τ δ X)

theorem pruning_attachment_envelope_measurable (MI : MirzakhaniIntegration G H T)
    {g n : ℕ} (τ δ : ℝ) :
    Measurable (pruningAttachmentEnvelope T (g := g) (n := n) τ δ) :=
  measurable_const.mul (((((allHighRetainedLeafStatistic_measurable T MI τ δ).add
    (allHighRetainedAncestorStatistic_measurable T MI τ δ)).add
    (disjointRootCenteringStatistic_measurable T MI τ δ)).add
    (allNestedRootCenterStatistic_measurable T MI true τ δ)).add
    (allNestedRootCenterStatistic_measurable T MI false τ δ))

/-- The sum has the original `δ R³ √η` expectation scale. -/
theorem pruning_attachment_envelope_mean_le_uniform (MI : MirzakhaniIntegration G H T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop, ∀ R δ : ℝ, 0 ≤ R → 0 ≤ δ → δ ≤ 1 →
      let τ := R / denseS P g (n g)
      (∫⁻ X, pruningAttachmentEnvelope T τ δ X ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (C * (δ * R ^ 3 * Real.sqrt (denseEta g (n g)))) := by
  obtain ⟨A, hA, ha⟩ := actual_high_retained_ancestor_mean_upper_uniform T MI
  obtain ⟨B, hB, hb⟩ := actual_high_retained_leaf_mean_upper_uniform T MI
  obtain ⟨D, hD, hd⟩ := actual_disjoint_root_centering_mean_upper_uniform T MI
  obtain ⟨N, hN, hh⟩ := actual_nested_root_center_mean_upper_uniform T MI
  obtain ⟨F, hF, hf⟩ := dense_attachment_moment_scales_le_uniform P
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds_uniform P
  let C := A + B + D + 2 * N
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨64 * C * F, by positivity, ?_⟩
  intro n hn
  filter_upwards [ha n hn, hb n hn, hd n hn, hh n hn, hf n hn, hscale n hn] with g hag hbg hdg hhg hfg hs
  intro R δ hR hδ hδ₁
  dsimp only
  let τ := R / denseS P g (n g)
  let ε := denseEpsilon g (n g)
  have hτ : 0 ≤ τ := div_nonneg hR hs.2.2.1.le
  have he : 0 ≤ ε := hs.1.le
  let μ := wpProbability G g (n g)
  let fl := allHighRetainedLeafStatistic T (g := g) (n := n g) τ δ
  let fa := allHighRetainedAncestorStatistic T (g := g) (n := n g) τ δ
  let fd := disjointRootCenteringStatistic T (g := g) (n := n g) τ δ
  let fn₁ := allNestedRootCenterStatistic T (g := g) (n := n g) true τ δ
  let fn₂ := allNestedRootCenterStatistic T (g := g) (n := n g) false τ δ
  let K₁ := (n g : ℝ) * δ * τ ^ 3 * ε ^ (-(3 / 2) : ℝ)
  let K₂ := δ * τ ^ 3 * ε ^ (-(2 : ℝ))
  let K₃ := δ * τ ^ 3 / (n g : ℝ) * ε ^ (-(7 / 2) : ℝ)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  have hl : Measurable fl := allHighRetainedLeafStatistic_measurable T MI τ δ
  have hm : Measurable fa := allHighRetainedAncestorStatistic_measurable T MI τ δ
  have hp : Measurable fd := disjointRootCenteringStatistic_measurable T MI τ δ
  have hn₁ : Measurable fn₁ := allNestedRootCenterStatistic_measurable T MI true τ δ
  have hn₂ : Measurable fn₂ := allNestedRootCenterStatistic_measurable T MI false τ δ
  have h1 : (∫⁻ X, fl X ∂μ) ≤ ENNReal.ofReal (B * K₁) := by
    convert hbg τ δ hτ hδ hδ₁ using 2
    dsimp [K₁]; ring
  have h2 : (∫⁻ X, fa X ∂μ) ≤ ENNReal.ofReal (A * K₁) := by
    convert hag τ δ hτ hδ hδ₁ using 2
    dsimp [K₁]; ring
  have h3 : (∫⁻ X, fd X ∂μ) ≤ ENNReal.ofReal (D * K₂) := by
    convert hdg τ δ hτ hδ hδ₁ using 2
    dsimp [K₂]; ring
  have h4 : (∫⁻ X, fn₁ X ∂μ) ≤ ENNReal.ofReal (N * K₃) := by
    convert hhg true τ δ hτ hδ hδ₁ using 2
    dsimp [K₃]; ring
  have h5 : (∫⁻ X, fn₂ X ∂μ) ≤ ENNReal.ofReal (N * K₃) := by
    convert hhg false τ δ hτ hδ hδ₁ using 2
    dsimp [K₃]; ring
  have hsum : (∫⁻ X, fl X + fa X + fd X + fn₁ X + fn₂ X ∂μ) ≤
      ENNReal.ofReal (B * K₁ + A * K₁ + D * K₂ + N * K₃ + N * K₃) := by
    rw [lintegral_add_right _ hn₂, lintegral_add_right _ hn₁, lintegral_add_right _ hp,
      lintegral_add_right _ hm]
    exact (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5).trans_eq (by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)])
  have hK : K₁ + K₂ + K₃ ≤ F * (δ * R ^ 3 * Real.sqrt (denseEta g (n g))) := by
    have h := hfg R δ hR hδ
    convert h using 1
    all_goals
      try dsimp [K₁, K₂, K₃, τ, ε]
      ring
  change (∫⁻ X, 64 * (fl X + fa X + fd X + fn₁ X + fn₂ X) ∂μ) ≤ _
  have hInt : (∫⁻ X, 64 * (fl X + fa X + fd X + fn₁ X + fn₂ X) ∂μ) =
      64 * (∫⁻ X, fl X + fa X + fd X + fn₁ X + fn₂ X ∂μ) :=
    lintegral_const_mul _ ((((hl.add hm).add hp).add hn₁).add hn₂)
  rw [hInt]
  refine (mul_le_mul' le_rfl hsum).trans ?_
  rw [show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hcoeff₁ : B + A ≤ C := by dsimp [C]; linarith
  have hcoeff₂ : D ≤ C := by dsimp [C]; linarith
  have hcoeff₃ : 2 * N ≤ C := by dsimp [C]; linarith
  calc
    _ = 64 * ((B + A) * K₁ + D * K₂ + (2 * N) * K₃) := by ring
    _ ≤ 64 * (C * K₁ + C * K₂ + C * K₃) := by gcongr
    _ = (64 * C) * (K₁ + K₂ + K₃) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hK (show 0 ≤ 64 * C by positivity)
      simpa only [mul_assoc] using h

theorem pruning_attachment_envelope_mean_le (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, ∀ R δ : ℝ, 0 ≤ R → 0 ≤ δ → δ ≤ 1 →
      let τ := R / denseS P g (n g)
      (∫⁻ X, pruningAttachmentEnvelope T τ δ X ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (C * (δ * R ^ 3 * Real.sqrt (denseEta g (n g)))) := by
  obtain ⟨K, hK, h⟩ := pruning_attachment_envelope_mean_le_uniform T MI
  exact ⟨K, hK, h n hn⟩

end WP.V5.Stage1.PruningAttachment
