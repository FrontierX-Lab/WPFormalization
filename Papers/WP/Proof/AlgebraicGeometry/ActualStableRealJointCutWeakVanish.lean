import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakShell

/-! A single integrable normal contraction makes the cutoff error vanish. -/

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

theorem shell_vanish {M : Set E} {H w : E → ℝ} {Q A : E → Alt d 2} {η : E → Alt d 1}
    (ho : IsOpen M) (hf : ∀ᵐ y, w y ≠ 0 → y ∈ M)
    (hh : ∀ x ∈ M, ContDiffAt ℝ 1 H x)
    (hi : ∀ j, Integrable (fun x => w x * shell M H Q η A j x))
    (hb : ∃ b, Integrable b ∧ ∀ᵐ x, x ∈ M →
      ‖w x * flux (Q x) (A x) (η x) (fderiv ℝ H x)‖ ≤ b x) :
    Tendsto (fun j => ∫ x, w x * shell M H Q η A j x) atTop (𝓝 0) := by
  obtain ⟨b, hB, hb⟩ := hb
  obtain ⟨C, hC, hc⟩ := Gauge.transition_bound
  rw [← integral_zero (RealModel d) ℝ]
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖b x‖)
    (fun j => (hi j).aestronglyMeasurable) (hB.norm.const_mul C) ?_ ?_
  · intro j
    filter_upwards [hf, hb] with x hx hb'
    by_cases hw : w x = 0
    · rw [hw, zero_mul, norm_zero]
      positivity
    have hm := hx hw
    obtain ⟨r, hr, he⟩ := gate_derivative (ho.mem_nhds hm) (hh x hm) j hc
    rw [shell, he, flux_smul, mul_left_comm (w x), norm_mul]
    exact mul_le_mul hr ((hb' hm).trans (le_abs_self _)) (norm_nonneg _) hC
  filter_upwards [hf] with x hx
  apply tendsto_nhds_of_eventually_eq
  by_cases hw : w x = 0
  · simp [hw]
  have hm := hx hw
  filter_upwards [gate_near (ho.mem_nhds hm) (hh x hm).continuousAt] with j hj
  rw [shell, hj.fderiv_eq, show (1 : E → ℝ) = fun _ => 1 from rfl, fderiv_const_apply,
    flux_zero, mul_zero]

theorem mass_flux (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hu : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (η : I → E → Alt d 1) (A : I → E → Alt d 2)
    (hq : ∀ i, ∀ x ∈ M i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ M i, Differentials (η i) (A i) x)
    (hQ : CompatibleOn C M Q) (hη : CompatibleOn C M η) (hA : CompatibleOn C M A)
    (ho : ∀ i, IsOpen (M i))
    (hf : ∀ k, ∀ᵐ y, U.weight k y ≠ 0 → y ∈ M (U.chart k))
    (H : I → E → ℝ) (hh : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (H i) x)
    (hz : ∀ i, ∀ x ∈ C.chart i, x ∉ M i → ∀ t : ℝ, ∀ᶠ y in 𝓝 x, y ∈ M i → t ≤ H i y)
    (hI : ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) →
      H (C.source e) x = H (C.target e) (C.arrow e x))
    (hi : ∀ k, Integrable (fun x => U.weight k x * liouville (Q (U.chart k) x)))
    (hj : ∀ k, Integrable (fun x =>
      U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x)))
    (hb : ∀ k, ∃ b, Integrable b ∧ ∀ᵐ x, x ∈ M (U.chart k) →
      ‖U.weight k x * flux (Q (U.chart k) x) (A (U.chart k) x) (η (U.chart k) x)
        (fderiv ℝ (H (U.chart k)) x)‖ ≤ b x) :
    (∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x)) =
        ∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x) := by
  obtain ⟨hs, ht⟩ := shell_limit C U hu M he Q η A hq ha hQ hη hA ho hf H hh hz hI hi hj
  have hv := tendsto_finsetSum Finset.univ fun k _ =>
    shell_vanish (ho _) (hf k) (hh _) (hs k) (hb k)
  simp only [Finset.sum_const_zero] at hv
  exact (sub_eq_zero.mp (tendsto_nhds_unique ht hv)).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
