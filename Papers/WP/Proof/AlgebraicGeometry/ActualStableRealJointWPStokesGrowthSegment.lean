import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesDisk

/-! A polynomial times an exponential is integrably small on a left half-strip. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem growth_factor (N : ℕ) {C : ℝ} (hc : 0 < C) :
    ∃ K > 0, ∀ x : ℝ, x ≤ 0 →
      C * (1 + |x|) ^ N * Real.exp x ≤ K * Real.exp (x / 2) := by
  let K := C * 2 ^ N * N.factorial * Real.exp (1 / 2)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K, hk, fun x hx => ?_⟩
  let t := (1 - x) / 2
  have ht : 0 ≤ t := by unfold t; linarith
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < N.factorial)).mp
    (Real.pow_div_factorial_le_exp t ht N)
  rw [abs_of_nonpos hx, show 1 + -x = 2 * t by unfold t; ring, mul_pow]
  calc
    _ ≤ C * (2 ^ N * (Real.exp t * N.factorial)) * Real.exp x := by gcongr
    _ = C * 2 ^ N * N.factorial * Real.exp (t + x) := by rw [Real.exp_add]; ring
    _ = _ := by
      rw [show t + x = 1 / 2 + x / 2 by unfold t; ring, Real.exp_add]
      unfold K
      ring

theorem exponential_segment {f : ℝ → E} {x y K : ℝ} (hk : 0 < K) (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ v : E, HasDerivAt f v t ∧ ‖v‖ ≤ K * Real.exp (t / 2)) :
    ‖f y - f x‖ ≤ 2 * K * Real.exp (y / 2) := by
  have hf : ContinuousOn f (Icc x y) := fun t ht =>
    (h t ht).choose_spec.1.continuousAt.continuousWithinAt
  let b := fun t : ℝ => 2 * K * Real.exp (t / 2)
  have hb (t : ℝ) : HasDerivAt b (K * Real.exp (t / 2)) t := by
    have h' := (((hasDerivAt_id' t).div_const 2).exp).const_mul (2 * K)
    convert h' using 1
    ring
  have hc : ‖f x - f x‖ ≤ b x := by
    rw [sub_self, norm_zero]
    unfold b
    positivity
  have hd (t) (ht : t ∈ Ico x y) :
      HasDerivWithinAt (fun u => f u - f x) (deriv f t) (Ici t) t := by
    obtain ⟨v, hv, _⟩ := h t (Ico_subset_Icc_self ht)
    rw [hv.deriv]
    exact (hv.sub_const _).hasDerivWithinAt
  have he (t) (ht : t ∈ Ico x y) : ‖deriv f t‖ ≤ K * Real.exp (t / 2) := by
    obtain ⟨v, hv, hh⟩ := h t (Ico_subset_Icc_self ht)
    rwa [hv.deriv]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (hf.sub continuousOn_const) hd hc hb he (right_mem_Icc.mpr hxy)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
