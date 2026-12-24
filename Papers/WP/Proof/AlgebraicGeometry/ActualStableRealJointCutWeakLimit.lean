import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakGate

/-! Dominated convergence applies only to the two endpoint densities. -/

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


variable {M : Set (RealModel d)} {H f : RealModel d → ℝ}

theorem gate_limit (ho : IsOpen M) (hh : ∀ x ∈ M, ContDiffAt ℝ 1 H x)
    (hz : ∀ᵐ x, f x ≠ 0 → x ∈ M) (hi : Integrable f) :
    (∀ j, Integrable (fun x => gate M H j x * f x)) ∧
      Tendsto (fun j => ∫ x, gate M H j x * f x) atTop (𝓝 (∫ x, f x)) := by
  have hm (j : ℕ) : AEStronglyMeasurable (fun x => gate M H j x * f x) := by
    have h : ContinuousOn (gate M H j) M := fun x hx =>
      (gate_smooth (ho.mem_nhds hx) (hh x hx) j).continuousAt.continuousWithinAt
    have hd : Measurable (gate M H j) := by
      refine measurable_of_restrict_of_restrict_compl ho.measurableSet
        h.domRestrict.measurable ?_
      have he : Mᶜ.domRestrict (gate M H j) = fun _ => 0 := by
        funext z
        change gate M H j z.val = 0
        rw [gate, indicator_of_notMem z.prop]
      rw [he]
      exact measurable_const
    exact hd.aestronglyMeasurable.mul hi.aestronglyMeasurable
  have hb (j : ℕ) : ∀ᵐ x, ‖gate M H j x * f x‖ ≤ ‖f x‖ := by
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (gate_unit _ _ _ _)
  refine ⟨fun j => hi.mono (hm j) (hb j),
    tendsto_integral_of_dominated_convergence _ hm hi.norm hb ?_⟩
  filter_upwards [hz] with x hx
  apply tendsto_nhds_of_eventually_eq
  by_cases h : f x = 0
  · simp [h]
  have h₁ := hx h
  filter_upwards [gate_near (ho.mem_nhds h₁) (hh x h₁).continuousAt] with j hj
  rw [hj.self_of_nhds, Pi.one_apply, one_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
