import Papers.WP.Proof.RandomGeometry.PrimitiveNonseparatingRare
import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingRare
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Quantitative exclusion on the same WP probability space for both topological types. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.RandomGeometry

open WP WP.External WP.V5.GenuineChildCut Filter Set MeasureTheory
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open scoped _root_.Topology ENNReal

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "M₀" => actual_joint_wp_cut_source.2.2.2.2.2.1

theorem actual_nonseparating_moment_upper :
    ∃ N : ℕ, ∀ g ≥ N, ∀ (n : ℕ) (L : ℝ), 0 ≤ L →
      (∫⁻ X : (G₀).Moduli g n (fun _ => 0),
        primitiveNonseparatingWindowSum T₀ X L ∂wpProbability G₀ g n) ≤
          ENNReal.ofReal (Real.exp L * L ^ 2) := by
  obtain ⟨N, hN⟩ := primitive_nonseparating_volume_ratio_bound jointTheory
  refine ⟨max 3 N, ?_⟩
  intro g hg n L hL
  obtain ⟨hv, hr⟩ := hN g ((le_max_right _ _).trans hg) n
  apply (primitiveNonseparating_probability_lintegral_upper T₀ M₀
    ((le_max_left _ _).trans hg) L hL hv).trans
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left hr (mul_nonneg (Real.exp_pos L).le (sq_nonneg L))
  change Real.exp L * (volumeModel jointTheory (g - 1) (n + 2) /
    volumeModel jointTheory g n) * (L ^ 2 / 2) ≤ Real.exp L * L ^ 2
  nlinarith only [h]

set_option maxHeartbeats 1400000 in
-- The two types are measured using the same labelled topology on a dependent family.
theorem actual_nonplanar_microscopic_bound (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᶠ g in atTop, (wpProbability G₀ g (n g)).real
      ({X | ∃ γ : (H₀).Primitive g (n g) X,
          (H₀).length γ ≤ t / Real.sqrt (pantsScale g (n g)) ∧
          WP.Critical.IsNonseparating T₀ γ} ∪
        {X | ∃ γ : (H₀).Primitive g (n g) X,
          (H₀).length γ ≤ t / Real.sqrt (pantsScale g (n g)) ∧
          IsPositiveGenusSeparating T₀ γ}) ≤
      2 * Real.exp 1 * (t ^ 2 / pantsScale g (n g)) := by
  obtain ⟨N, hN⟩ := primitiveNonseparating_probability_uniform_upper T₀ M₀
  obtain ⟨C, _, M, hM⟩ := primitive_separating_volume_sum_uniform jointTheory
  obtain ⟨K, hK⟩ := exists_nat_gt C
  have hq := WP.Spectral.pantsScale_tendsto_atTop n hn
  have hL : Tendsto (fun g => t / Real.sqrt (pantsScale g (n g))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hq)).const_mul t
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M, eventually_ge_atTop K,
    eventually_ge_atTop (3 : ℕ), WP.Spectral.fast_cusps_eventually_two n hn,
    hL.eventually (gt_mem_nhds zero_lt_one), hq.eventually (eventually_gt_atTop 0)]
      with g gn gm gk hg hn' hl hpos
  let L := t / Real.sqrt (pantsScale g (n g))
  have h0 : 0 ≤ L := div_nonneg ht (Real.sqrt_nonneg _)
  have hV := diagonal_volume_pos_nonempty jointTheory g (n g)
    (by omega) (by unfold Stable; omega)
  refine (measureReal_union_le _ _).trans ((add_le_add (hN g gn (n g) L h0)
    (primitiveSeparating_probability_upper T₀ M₀ hg L h0 hV)).trans ?_)
  have h1 : primitiveSeparatingVolumeSum jointTheory g (n g) ≤ 1 := by
    refine (hM g gm _).trans ((div_le_one (by positivity : 0 < (g : ℝ))).mpr ?_)
    exact hK.le.trans (Nat.cast_le.mpr gk)
  have h2 : primitiveSeparatingWindowEnvelope jointTheory g (n g) L ≤ Real.exp L * L ^ 2 := by
    unfold primitiveSeparatingWindowEnvelope
    have h := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ Real.exp L * (L ^ 2 / 2) by positivity)
    nlinarith only [h, mul_nonneg (Real.exp_pos L).le (sq_nonneg L)]
  have h3 : Real.exp L * L ^ 2 ≤ Real.exp 1 * L ^ 2 :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_of_lt hl)) (sq_nonneg L)
  apply (add_le_add h3 (h2.trans h3)).trans
  unfold L
  rw [div_pow, Real.sq_sqrt (le_of_lt hpos)]
  exact le_of_eq (by ring)

end WP.RandomGeometry
