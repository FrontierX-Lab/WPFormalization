import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSmallProjection
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLimitGeodesics
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRadialLimit

/-! The exact finite geodesic meshes may be used at a random distance
without any deterministic bound on the diameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding Mark

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

def Mesh (w : Boltzmann.Triple) (s t : I) (n : ℕ) (x : ℕ → I) (a : ℝ) : Prop :=
  x 0 = s ∧ x (n + 1) = t ∧ 0 ≤ a ∧ ((n : ℝ) + 1) * a = w.2 (s, t) ∧
    ∀ i ≤ n, w.2 (x i, x (i + 1)) = a

theorem ae_short_mesh (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {b : ℝ} (hb : 1 / 2 < b) :
    ∀ᵐ w ∂μ.toMeasure, ∀ s t : I,
      (∀ n : ℕ, ∃ x a, Mesh w s t n x a) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ x a, Mesh w s t (2 ^ j) x a →
        ∀ i ≤ 2 ^ j, dist (proj w (x i)) (proj w (x (i + 1))) ≤ C * b ^ j := by
  filter_upwards [ae_mesh_projection hφ hμ hb, ae_geodesic_mesh hφ hμ] with w h hg
  intro s t
  obtain ⟨C, hC, h⟩ := h (w.2 (s, t))
  refine ⟨hg s t, C, hC, ?_⟩
  filter_upwards [h] with j hj
  intro x a hx i hi
  apply hj
  rw [hx.2.2.2.2 i hi, ← hx.2.2.2.1, le_div_iff₀ (by positivity)]
  push_cast
  linarith only [hx.2.2.1]

theorem choose_mesh_rate {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ b : ℝ, 1 / 2 < b ∧ ∀ K : ℝ,
      Tendsto (fun j : ℕ => (1 + (((2 ^ j : ℕ) : ℝ) * (K * c ^ j))) * b ^ j) atTop (𝓝 0) := by
  let b := 3 / (4 + 2 * c)
  have hb : 1 / 2 < b := by
    unfold b
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hb' : b < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hb₀ : 0 ≤ b := by linarith
  have hcb : 2 * c * b < 1 := by
    unfold b
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    linarith
  refine ⟨b, hb, fun K => ?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb').add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hcb).const_mul K)
  rw [mul_zero, add_zero] at ht
  refine ht.congr fun n => ?_
  push_cast
  rw [mul_pow, mul_pow]
  ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
