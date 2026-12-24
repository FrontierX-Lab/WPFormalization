import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiBounded

/-! A square-integrable weakly holomorphic function on the plane vanishes. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open scoped Convolution ENNReal
local notation "L" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

theorem weak_zero {f : ℂ → ℂ} (hf : MemLp f 2 volume) (hh : WeakHolomorphic f) :
    ∀ᵐ x, f x = 0 := by
  let r : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  let φ (n : ℕ) : ContDiffBump (0 : ℂ) := ⟨r n / 2, r n, half_pos (hp n), half_lt_self (hp n)⟩
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n => (mul_div_cancel₀ (r n) (by norm_num : (2 : ℝ) ≠ 0)).symm.le
  have hm := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ)
    ht hu (hf.locallyIntegrable (by norm_num))
  obtain ⟨x, hx⟩ := hm.exists
  have he : f =ᵐ[volume] fun _ => f x := by
    filter_upwards [hm] with y hy
    exact tendsto_nhds_unique_of_eventuallyEq hy hx (Eventually.of_forall fun n =>
      convolution_constant hf hh ((φ n).contDiff_normed)
        ((φ n).hasCompactSupport_normed) y x)
  have hc := hf.ae_eq he
  have hz : f x = 0 := (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num)).mp hc |>.resolve_right (by
      rw [measure_univ_of_isAddLeftInvariant]
      exact lt_irrefl _)
  filter_upwards [he] with y hy using hy.trans hz

end WP.Analysis.PlanarRegularity.Beltrami
