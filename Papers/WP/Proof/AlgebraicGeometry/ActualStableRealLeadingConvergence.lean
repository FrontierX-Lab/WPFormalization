import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingDomination

/-! Convergence of the unfolded length integrals, including the unbounded tails. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {l : E → ℝ}
  {f : ℝ → E → ℝ} {w : E → ℝ}

theorem Controlled.limit (h : Controlled μ l f) (hl : Measurable l) (q : ℝ)
    (hf : ∀ᵐ t ∂μ, Tendsto (fun r => f r t) atTop (𝓝 (w t))) :
    Integrable (fun t => tent q (l t) * w t) μ ∧
    Tendsto (fun r => ∫ t, kernel r q (l t) * f r t ∂μ) atTop
      (𝓝 (∫ t, tent q (l t) * w t ∂μ)) := by
  obtain ⟨B, hB, h⟩ := h
  let C := exp q + exp (-q)
  let F (r : ℝ) (t : E) := kernel r q (l t) * f r t
  let G (t : E) := tent q (l t) * w t
  have m (r : ℝ) (hr : 2 ≤ r) : AEStronglyMeasurable (F r) μ := by
    have hm : Measurable (fun t => kernel r q (l t)) := by unfold kernel soft; fun_prop
    exact hm.aestronglyMeasurable.mul (h r hr).1
  have b (r : ℝ) (hr : 2 ≤ r) : ∀ᵐ t ∂μ, ‖F r t‖ ≤ C * B t := by
    filter_upwards [(h r hr).2] with t ht
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_right (kernel_bound hr q (l t)) (abs_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have p : ∀ᵐ t ∂μ, Tendsto (fun r => F r t) atTop (𝓝 (G t)) :=
    hf.mono fun t ht => (kernel_limit _ _).mul ht
  refine ⟨?_, tendsto_integral_filter_of_dominated_convergence _
    ((eventually_ge_atTop _).mono m) ((eventually_ge_atTop _).mono b) (hB.const_mul C) p⟩
  let s (n : ℕ) := (n : ℝ) + 2
  have hs : Tendsto s atTop atTop := by
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  have hs' (n : ℕ) : 2 ≤ s n := by simp [s]
  have pc : ∀ᵐ t ∂μ, Tendsto (fun n => F (s n) t) atTop (𝓝 (G t)) :=
    p.mono fun _ ht => ht.comp hs
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => m (s n) (hs' n)) pc,
    hasFiniteIntegral_of_dominated_convergence (hB.const_mul C).hasFiniteIntegral
      (fun n => b (s n) (hs' n)) pc⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
