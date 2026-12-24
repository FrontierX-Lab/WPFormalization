import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingTent

/-! Signed one-cuff and two-cuff convergence at each physical boundary length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

theorem tent_triangle (q : ℝ) (hq : 0 ≤ q) (f : ℝ → ℝ → ℝ)
    (hi : Integrable (fun z => tent q (total z) * f z.1 z.2) quadrant) :
    (∫ z, tent q (total z) * f z.1 z.2 ∂quadrant) = triangle q f := by
  rw [integral_prod _ hi]
  refine ray_clip q hq _ _ (fun t hp ht => ?_) (fun t ht => ?_)
  · rw [← tent_gap_nonneg (q - t) (by linarith)]
    refine integral_congr_ae ?_
    filter_upwards [ray_pos] with s hs
    simp only [total, tent, max_eq_right (by linarith : -q - t - s ≤ 0),
      max_eq_right (by linarith : -(q - t) - s ≤ 0), sub_add_eq_sub_sub]
  · have H : (fun s => tent q (total (t, s)) * f t s) =ᵐ[ray] fun _ => 0 := by
      filter_upwards [ray_pos] with s hs
      rw [tent_zero _ _ hq (by unfold total; dsimp; linarith), zero_mul]
    rw [integral_congr_ae H, integral_zero]

theorem W_odd (g : ℕ) (L : List ℝ) (t : ℝ) : W g (-t :: L) = - W g (t :: L) := by
  unfold W
  simp only [List.length_cons]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := rows_length hd
  cases d with
  | nil => simp at h
  | cons k d =>
    rw [block_cons, block_cons, D, D, Odd.neg_pow (by simp) t, neg_div, neg_mul, mul_neg]

def flow (g : ℕ) (r q : ℝ) (L : List ℝ) :=
  ∫ t, kernel r q t * sheet g r (t :: L) ∂ray

def interior (r q : ℝ) (f : ℝ → ℝ → ℝ) :=
  ∫ t, ∫ s, kernel r q (t + s) * f t s ∂ray ∂ray

theorem Controlled.interior_eq (q : ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (h : Controlled quadrant total (fun r z => f r z.1 z.2))
    (r : ℝ) (hr : 2 ≤ r) :
    (∫ z, kernel r q (total z) * f r z.1 z.2 ∂quadrant) = interior r q (f r) := by
  obtain ⟨B, hB, h⟩ := h
  apply integral_prod
  refine (hB.const_mul (exp q + exp (-q))).mono' ?_ ?_
  · have hm : Measurable (fun z => kernel r q (total z)) := by
      unfold kernel soft total
      fun_prop
    exact hm.aestronglyMeasurable.mul (h r hr).1
  filter_upwards [(h r hr).2] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_right (kernel_bound hr q _) (abs_nonneg _)).trans ?_
  rw [mul_assoc, mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem flow_limit (h : PhysicalApproximation) (g : ℕ) (q : ℝ) (L : List ℝ)
    (hp : ∀ x ∈ L, 0 ≤ x) :
    Tendsto (fun r => flow g r q L) atTop (𝓝 (gap q (fun t => W g (t :: L)))) := by
  rw [← tent_gap q _ (W_odd g L)]
  refine ((control_one h g L hp).limit measurable_id q
    (w := fun t => W g (t :: L)) ?_).2
  filter_upwards [ray_pos] with t ht
  exact sheet_limit h g (t :: L) (by simpa [ht.le] using hp)

theorem interior_limit (q : ℝ) (hq : 0 ≤ q) (f : ℝ → ℝ → ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (h : Controlled quadrant total (fun r z => f r z.1 z.2))
    (hf : ∀ t s : ℝ, 0 < t → 0 < s → Tendsto (fun r => f r t s) atTop (𝓝 (w t s))) :
    Tendsto (fun r => interior r q (f r)) atTop (𝓝 (triangle q w)) := by
  have H := h.limit (by unfold total; fun_prop) q
    (w := fun z => w z.1 z.2) (quadrant_pos.mono fun z hz => hf _ _ hz.1 hz.2)
  rw [← tent_triangle q hq w H.1]
  exact H.2.congr' ((eventually_ge_atTop _).mono (h.interior_eq q f))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
