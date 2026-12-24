import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointAuxiliary
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.PositiveGenusTilt

/-! Control of the actual endpoint deficit and both logarithmic slopes along a tilt. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseGeometry.EndpointPositive
open Set WP.Analysis

/-- Throughout a tilt by at most one quarter of the parent deficit, the
remaining radius deficit is at least one half of the parent deficit. -/
lemma tilt_deficit_half (x s : ℝ) (hx : x ∈ Ioo (0 : ℝ) xCritical)
    (hs : s ∈ Icc (0 : ℝ) ((1 - x / xCritical) / 4)) :
    (1 - x / xCritical) / 2 ≤ 1 - x * Real.exp s / xCritical := by
  have hq : 0 < x / xCritical := div_pos hx.1 xCritical_pos_parameter
  have hq1 : x / xCritical < 1 := (div_lt_one xCritical_pos_parameter).mpr hx.2
  have hs1 : s < 1 := by linarith [hs.2]
  have he := Real.exp_bound_div_one_sub_of_interval hs.1 hs1
  have h := mul_le_mul_of_nonneg_left he hq.le
  have hb : (x / xCritical) * (1 / (1 - s)) ≤ 1 - (1 - x / xCritical) / 2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ (sub_pos.mpr hs1)).mpr
    nlinarith [hs.2, mul_nonneg hs.1 (sub_nonneg.mpr hq1.le)]
  rw [mul_div_right_comm]
  linarith [h.trans hb]

/-- Both logarithmic variations stay of size tilt/deficit at the same physical
radius. The base radius bounds retain their endpoint powers. -/
theorem tilt_bounds :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical, EndpointBounds c C x ∧
        ∀ v ∈ Icc (0 : ℝ) ((1 - x / xCritical) / 4),
        x * Real.exp v ∈ Ioo (0 : ℝ) xCritical ∧
        |Real.log (endpointRho (x * Real.exp v)) - Real.log (endpointRho x)| ≤
          (2 * C / (1 - x / xCritical)) * v ∧
        |Real.log (endpointZ (x * Real.exp v)) - Real.log (endpointZ x)| ≤
          (2 * C / (1 - x / xCritical)) * v := by
  obtain ⟨c,C,x₀,hc,hC,hx₀,hx₀c,hbound⟩ := EndpointAux.plain_bounds
  refine ⟨c,C,x₀,hc,hC,hx₀,hx₀c,fun x hx => ⟨hbound x hx,?_⟩⟩
  intro v hv
  have hx' : x ∈ Ioo (0 : ℝ) xCritical := ⟨hx₀.trans hx.1,hx.2⟩
  have hε : 0 < 1 - x / xCritical :=
    sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hx.2)
  have ht (s : ℝ) (hs : s ∈ Icc (0 : ℝ) v) :
      x * Real.exp s ∈ Ioo x₀ xCritical :=
    EndpointAux.tilt_mem x₀ x s hx₀ hx ⟨hs.1,by linarith [hs.2,hv.2]⟩
  have hder (s : ℝ) (hs : s ∈ Icc (0 : ℝ) v) :=
    PositiveGenus.log_endpoint_differentiable (x * Real.exp s)
      ⟨(hx₀.trans (ht s hs).1).le,(ht s hs).2⟩
  have hsum (s : ℝ) (hs : s ∈ Icc (0 : ℝ) v) :
      |(x * Real.exp s) * deriv (fun z => Real.log (endpointRho z)) (x * Real.exp s)| +
      |(x * Real.exp s) * deriv (fun z => Real.log (endpointZ z)) (x * Real.exp s)| ≤
      2 * C / (1 - x / xCritical) := by
    have hδ := tilt_deficit_half x s hx' ⟨hs.1,hs.2.trans hv.2⟩
    have h := (hbound _ (ht s hs)).2.2.2.2
    calc
      _ ≤ C / (1 - x * Real.exp s / xCritical) := h
      _ ≤ C / ((1 - x / xCritical) / 2) :=
        div_le_div_of_nonneg_left hC.le (by positivity) hδ
      _ = _ := by field_simp [hε.ne']
  have htv := ht v ⟨hv.1,le_rfl⟩
  refine ⟨⟨hx₀.trans htv.1,htv.2⟩,?_,?_⟩
  · apply PositiveGenus.log_tilt_variation_of_slope (fun z => Real.log (endpointRho z)) x v _ hv.1
    · exact fun s hs => (hder s hs).1
    · intro s hs
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hsum s hs)
  · apply PositiveGenus.log_tilt_variation_of_slope (fun z => Real.log (endpointZ z)) x v _ hv.1
    · exact fun s hs => (hder s hs).2
    · intro s hs
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hsum s hs)

end WP.V5.DenseGeometry.EndpointPositive
