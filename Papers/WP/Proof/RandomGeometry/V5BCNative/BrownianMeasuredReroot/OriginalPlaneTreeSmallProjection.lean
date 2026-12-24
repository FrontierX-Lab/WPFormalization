import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeProjectionModulus
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeQuotientChains

/-! Every subsequential weak limit identifies exactly the same pairs as
the coded metric. This assertion does not require the geodesic star bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding Mark

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

theorem ae_small_projection (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {b : ℝ} (hb : 1 / 2 < b) :
    ∀ᵐ w ∂μ.toMeasure, ∀ᶠ j : ℕ in atTop, ∀ s t : I,
      w.2 (s, t) ≤ 1 / (64 * (2 : ℝ) ^ j) → dist (proj w s) (proj w t) ≤ b ^ j := by
  filter_upwards [ae_projection_modulus hφ hμ hb, ae_triple_geometry hφ hμ] with w h hg
  exact h hg.1 hg.2.1 hg.2.2

theorem ae_projection_zero (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, ∀ s t : I, w.2 (s, t) ≤ 0 ↔ proj w s = proj w t := by
  filter_upwards [ae_small_projection hφ hμ (show (1 : ℝ) / 2 < 3 / 4 by norm_num),
    ae_triple_geometry hφ hμ] with w h hg
  intro s t
  constructor
  · intro hst
    apply dist_le_zero.mp
    apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (3 : ℝ) / 4 by norm_num) (by norm_num))
    filter_upwards [h] with j hj
    exact hj s t (hst.trans (by positivity))
  · intro he
    exact (hg.2.1 s t).trans (dist_le_zero.mpr he)

theorem ae_mesh_projection (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {b : ℝ} (hb : 1 / 2 < b) :
    ∀ᵐ w ∂μ.toMeasure, ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ s t : I,
      w.2 (s, t) ≤ L / (2 : ℝ) ^ j → dist (proj w s) (proj w t) ≤ C * b ^ j := by
  filter_upwards [ae_small_projection hφ hμ hb] with w h
  intro L
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (64 * L) (show (1 : ℝ) < 2 by norm_num)
  have hb' : 0 < b := by linarith
  refine ⟨(b ^ k)⁻¹, by positivity, ?_⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (J + k)] with j hj
  intro s t hst
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
  rw [pow_add, inv_mul_cancel_left₀ (by positivity)]
  refine hJ n (by omega) s t (hst.trans ?_)
  rw [pow_add]
  field_simp
  linarith

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
