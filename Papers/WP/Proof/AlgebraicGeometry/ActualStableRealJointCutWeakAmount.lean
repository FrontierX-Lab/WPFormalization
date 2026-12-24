import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakSuccessive

/-! Retain the signed inner contribution when removing the transverse cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {I J : Type} {N : ℕ}

theorem rim_amount (μ F Z : Fin N → E → ℝ) (hm : ∀ k, Measurable (μ k))
    (hi : ∀ k, Integrable (F k)) (hp : ∀ k, ∀ᵐ x, F k x ≠ 0 → 0 < μ k x)
    (b : ℝ) (hz : (∀ᶠ s in 𝓝[>] 0, ∀ k, Integrable (fun y => deriv (rise s) (μ k y) * Z k y)) ∧
      Tendsto (fun s => ∑ k, ∫ y, deriv (rise s) (μ k y) * Z k y) (𝓝[>] 0) (𝓝 b))
    (he : ∀ᶠ s in 𝓝[>] 0, (∑ k, ∫ y, deriv (rise s) (μ k y) * Z k y +
      rise s (μ k y) * F k y) = 0) :
    b = -(∑ k, ∫ y, F k y) := by
  have h (k) := rise_limit (hi k) (hm k) (hp k)
  have hl := hz.2.add (tendsto_finsetSum Finset.univ fun k _ => (h k).2)
  rw [eq_neg_iff_add_eq_zero]
  refine tendsto_nhds_unique hl (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [he, hz.1] with s hs hi'
  rw [← Finset.sum_add_distrib, ← hs]
  refine Finset.sum_congr rfl fun k _ => (integral_add (hi' k) ((h k).1 s)).symm

theorem rim_amount_limit (μ F : Fin N → E → ℝ) (M : Fin N → Set E)
    (χ : ℕ → Fin N → E → ℝ) (hm : ∀ k, Measurable (μ k)) (ho : ∀ k, IsOpen (M k))
    (hi : ∀ k, Integrable (F k)) (hf : ∀ k, ∀ᵐ x, F k x ≠ 0 → x ∈ M k)
    (hp : ∀ k, ∀ x ∈ M k, 0 < μ k x)
    (hh : ∀ j k, ∀ x ∈ M k, ContDiffAt ℝ 1 (χ j k) x ∧ ‖χ j k x‖ ≤ 1)
    (hl : ∀ k, ∀ x ∈ M k, Tendsto (fun j => χ j k x) atTop (𝓝 1))
    (B : ℕ → ℝ) (h : ∀ j, ∃ Z : Fin N → E → ℝ,
      ((∀ᶠ s in 𝓝[>] 0, ∀ k, Integrable (fun y => deriv (rise s) (μ k y) * Z k y)) ∧
      Tendsto (fun s => ∑ k, ∫ y, deriv (rise s) (μ k y) * Z k y) (𝓝[>] 0) (𝓝 (B j))) ∧
      ∀ᶠ s in 𝓝[>] 0, (∑ k, ∫ y, deriv (rise s) (μ k y) * Z k y +
        rise s (μ k y) * (χ j k y * F k y)) = 0) :
    Tendsto B atTop (𝓝 (-(∑ k, ∫ y, F k y))) := by
  have hs (k) := cutoff_limit (ho k) (hi k) (hf k) (fun j => χ j k) (fun j => hh j k) (hl k)
  refine (tendsto_finsetSum Finset.univ fun k _ => (hs k).2).neg.congr'
    (Eventually.of_forall fun j => ?_)
  symm
  obtain ⟨Z, hz, he⟩ := h j
  refine rim_amount μ _ Z hm (fun k => (hs k).1 j) ?_ (B j) hz he
  intro k
  filter_upwards [hf k] with x hx hy using hp k x (hx (right_ne_zero_of_mul hy))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
