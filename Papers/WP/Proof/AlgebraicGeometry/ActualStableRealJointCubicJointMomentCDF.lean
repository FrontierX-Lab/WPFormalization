import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMoment

/-! Fubini for the product of arbitrarily many moment tests at independent scales. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open Filter MeasureTheory Set Physical.Weak Drop.MeasuredCut

variable {q : ℕ} {X : Type*} [MeasurableSpace X]

theorem joint_distribution (μ : Measure X) [IsFiniteMeasure μ]
    (M : Fin q → X → ℝ) (hm : ∀ i, Measurable (M i)) (hp : ∀ i x, 0 ≤ M i x)
    (k : Fin q → ℕ) {s : Fin q → ℝ} (hs : ∀ i, 0 < s i) :
    (Integrable (fun x => ∏ i, iteratedDeriv (k i + 1) (rise (s i)) (M i x)) μ) ∧
    (IntegrableOn (fun z => (μ {x | ∀ i, M i x < z i}).toReal * momentKernel k s z)
      (momentBox s)) ∧
    (∫ x, ∏ i, iteratedDeriv (k i + 1) (rise (s i)) (M i x) ∂μ) =
      ∫ z in momentBox s, (μ {x | ∀ i, M i x < z i}).toReal * momentKernel k s z := by
  let U : Set (X × (Fin q → ℝ)) := {p | ∀ i, M i p.1 < p.2 i}
  have hU : MeasurableSet U := by
    rw [show U = ⋂ i, {p : X × (Fin q → ℝ) | M i p.1 < p.2 i} by ext; simp [U]]
    exact MeasurableSet.iInter fun i => measurableSet_lt ((hm i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)
  let F (x : X) (z : Fin q → ℝ) := U.indicator (fun p => momentKernel k s p.2) (x,z)
  have hi : Integrable (Function.uncurry F) (μ.prod (volume.restrict (momentBox s))) :=
    ((moment_kernel_integrable k s).comp_snd μ).indicator hU
  have he (x : X) : (∫ z in momentBox s, F x z) =
      ∏ i, iteratedDeriv (k i + 1) (rise (s i)) (M i x) :=
    moment_layers k (x := fun i => M i x) hs (fun i => hp i x)
  have hf (z : Fin q → ℝ) : (∫ x, F x z ∂μ) =
      (μ {x | ∀ i, M i x < z i}).toReal * momentKernel k s z := by
    have hu : MeasurableSet {x | ∀ i, M i x < z i} :=
      hU.preimage (measurable_id.prodMk measurable_const)
    change (∫ x, {x | ∀ i, M i x < z i}.indicator (fun _ => momentKernel k s z) x ∂μ) = _
    rw [integral_indicator hu, setIntegral_const, smul_eq_mul]
    rfl
  have h := integral_integral_swap hi
  simp_rw [he,hf] at h
  exact ⟨hi.integral_prod_left.congr (Eventually.of_forall he),
    hi.integral_prod_right.congr (Eventually.of_forall hf), h⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
