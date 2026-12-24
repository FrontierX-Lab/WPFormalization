import Papers.WP.Proof.AlgebraicGeometry.ActualCrossingTangentialDerivative

/-! Integration along one coordinate segment yields one additional vanishing factor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Crossing

open Filter Metric
open scoped _root_.Topology ContDiff

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def product (s : Finset (Fin d)) (z : Model d) : ℝ := ∏ i ∈ s, ‖z i‖ ^ 2

theorem nonneg (s : Finset (Fin d)) (z : Model d) : 0 ≤ product s z :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem replace {s : Finset (Fin d)} {j : Fin d} (hj : j ∉ s) (z : Model d) (t : ℂ) :
    product s (Function.update z j t) = product s z := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (show i ≠ j from fun e => hj (e ▸ hi))]

theorem along_bound {f : Model d → E} {s : Finset (Fin d)} {j : Fin d} (hj : j ∉ s)
    (hr : LocallySmooth f) (hz : ∀ᶠ x in 𝓝 (0 : Model d), x j = 0 → f x = 0)
    {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ x in 𝓝 (0 : Model d), ‖part j f x‖ ≤ B * product s x * ‖x j‖ ^ m) :
    ∀ᶠ x in 𝓝 (0 : Model d), ‖f x‖ ≤ B * product s x * ‖x j‖ ^ (m+1) := by
  obtain ⟨r,hr₀,hr'⟩ := Metric.mem_nhds_iff.mp (h.and (hz.and hr))
  filter_upwards [ball_mem_nhds 0 hr₀] with x hx
  rw [mem_ball,dist_zero_right] at hx
  let g := Function.update x j
  have hgj (t : ℂ) : g t j = t := Function.update_self _ _ _
  have hg (t : ℂ) : HasFDerivAt g (axis j) t := by
    have he : g = fun z => Function.update x j 0 + axis j z := by
      funext z i
      by_cases hi : i = j
      · subst i
        simp [g,axis_eq]
      · simp [g,hi,axis_ne hi]
    rw [he]
    exact (axis j).hasFDerivAt.const_add _
  let D := closedBall (0 : ℂ) ‖x j‖
  have hn (t : ℂ) (ht : t ∈ D) : g t ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right]
    apply lt_of_le_of_lt _ hx
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    by_cases hi : i = j
    · subst i
      rw [hgj]
      exact (show ‖t‖ ≤ ‖x j‖ by simpa [D,mem_closedBall] using ht).trans (norm_le_pi_norm x j)
    · rw [show g t i = x i from Function.update_of_ne hi _ _]
      exact norm_le_pi_norm _ _
  have hd (t : ℂ) (ht : t ∈ D) : HasFDerivAt (f ∘ g) (part j f (g t)) t :=
    ((hr' (hn t ht)).2.2.differentiableAt (by simp)).hasFDerivAt.comp t (hg t)
  have hb (t : ℂ) (ht : t ∈ D) :
      ‖fderiv ℝ (f ∘ g) t‖ ≤ B * product s x * ‖x j‖ ^ m := by
    rw [(hd t ht).fderiv]
    apply (hr' (hn t ht)).1.trans
    rw [replace hj,hgj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by simpa [D,mem_closedBall] using ht) m) (mul_nonneg hB (nonneg _ _))
  have h₀ : (0 : ℂ) ∈ D := mem_closedBall_self (norm_nonneg _)
  have h₁ : x j ∈ D := by simp [D]
  have h₂ := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (hd t ht).differentiableAt) hb h₀ h₁
  have hz' := (hr' (hn 0 h₀)).2.1 (hgj 0)
  simpa only [Function.comp_apply,show g (x j) = x from Function.update_eq_self _ _,hz',
    sub_zero,pow_succ,mul_assoc] using h₂

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Crossing
