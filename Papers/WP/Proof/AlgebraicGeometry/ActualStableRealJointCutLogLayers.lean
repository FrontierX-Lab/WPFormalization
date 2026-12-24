import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogScale

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



def layer (ρ : E → ℝ) (j : ℕ) :=
  ρ ⁻¹' Ioo (radius j / 4) (radius j / 2)

theorem disjoint_layers {ρ : E → ℝ} {i j : ℕ} {x : E}
    (hi : x ∈ layer ρ i) (hj : x ∈ layer ρ j) : i = j := by
  change ρ x ∈ Ioo (radius i / 4) (radius i / 2) at hi
  change ρ x ∈ Ioo (radius j / 4) (radius j / 2) at hj
  rcases lt_trichotomy i j with h|h|h
  · linarith [radius_half h,hi.1,hj.2]
  · exact h
  linarith [radius_half h,hj.1,hi.2]

theorem layer_summable {ρ f : E → ℝ} (hρ : Measurable ρ) (hf : Integrable f) :
    Summable fun j => ∫ x, (layer ρ j).indicator (fun y => ‖f y‖) x := by
  let g := fun j => (layer ρ j).indicator (fun y => ‖f y‖)
  have hi (j : ℕ) : Integrable (g j) := hf.norm.indicator (hρ measurableSet_Ioo)
  apply summable_of_sum_le (c := ∫ x, ‖f x‖)
  · intro j
    exact integral_nonneg (fun x => indicator_nonneg (fun _ _ => norm_nonneg _) x)
  intro s
  rw [← integral_finsetSum s (fun j _ => hi j)]
  refine integral_mono (integrable_finsetSum _ (fun j _ => hi j)) hf.norm fun x => ?_
  by_cases h : ∃ j ∈ s, x ∈ layer ρ j
  · obtain ⟨j,hj,hx⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj]
    · exact (indicator_of_mem hx (fun y => ‖f y‖)).le
    exact fun i _ hn => indicator_of_notMem (fun hu => hn (disjoint_layers hu hx)) _
  have hz (i) (hi : i ∈ s) : x ∉ layer ρ i := fun h' => h ⟨i,hi,h'⟩
  rw [Finset.sum_eq_zero (fun i hi => indicator_of_notMem (hz i hi) _)]
  exact norm_nonneg _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
