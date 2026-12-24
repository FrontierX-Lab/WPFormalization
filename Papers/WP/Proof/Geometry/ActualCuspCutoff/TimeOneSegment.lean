import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneSlope

/-! Uniform finite differences on each sufficiently short coordinate segment. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

open WP.V5.Spectral.PlanarCutoffs.TimeOne.Compact

theorem cosh_coordinates (z q : ℍ) :
    z.im ≤ 4 * Real.cosh (dist z q) * q.im ∧
      |q.re - z.re| ≤ 4 * Real.cosh (dist z q) * q.im := by
  have h : Real.cosh (dist z q) * (2 * z.im * q.im) =
      (z.re - q.re) ^ 2 + z.im ^ 2 + q.im ^ 2 :=
    (eq_div_iff (by positivity)).mp (UpperHalfPlane.cosh_dist' z q)
  have hz := z.im_pos
  constructor
  · apply le_of_mul_le_mul_right _ hz
    nlinarith only [h,sq_nonneg (z.re - q.re),sq_nonneg q.im,sq_nonneg z.im]
  · apply le_of_mul_le_mul_right _ hz
    rw [abs_sub_comm]
    nlinarith only [h,sq_nonneg (|z.re - q.re| - z.im),sq_abs (z.re - q.re),
      sq_nonneg (z.re - q.re),sq_nonneg q.im,sq_nonneg z.im]

def basisDirection (v : Plane) : Prop := v = (1,0) ∨ v = (0,1)

theorem basis_slope (n : ℕ) {w : ℝ} (hw : 0 < w)
    {g : Plane → ℝ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn upperPlane (fun v => (g v : ℂ)) gx gy)
    (p z : ℍ) (hz : dist p z ≤ 1) (hm : moment gx gy p ≠ ⊤)
    (hs : p.im ≤ 2 * z.im) {v : Plane} (hv : basisDirection v) :
    ‖fderiv ℝ (weightedMean (truncation n hw) g) (planeCoordinates z) v‖ ≤
      2 / p.im * slopeCost gx gy p * (1 + w ^ 2)⁻¹ := by
  let D := fderiv ℝ (weightedMean (truncation n hw) g) (planeCoordinates z)
  have H : ‖D (z.im • v)‖ ≤ slopeCost gx gy p * (1 + w ^ 2)⁻¹ := by
    rcases hv with rfl | rfl
    · rw [show z.im • ((1,0) : Plane) = affineField z.im 0 (planeCoordinates z) by
        simp [affineField,Prod.smul_mk]]
      apply weightedMean_slope n hw h p z hz hm
      intro q
      simp only [zero_mul, add_zero, abs_zero, abs_of_pos z.im_pos]
      exact ⟨(cosh_coordinates _ _).1,by positivity⟩
    · rw [show z.im • ((0,1) : Plane) = affineField (-z.re) 1 (planeCoordinates z) by
        simp [affineField,planeCoordinates,Prod.smul_mk]]
      apply weightedMean_slope n hw h p z hz hm
      intro q
      rw [one_mul,one_mul,add_comm,← sub_eq_add_neg,abs_of_pos q.im_pos]
      exact ⟨(cosh_coordinates _ _).2,
        le_mul_of_one_le_left q.im_pos.le (by linarith [Real.one_le_cosh (dist z q)])⟩
  rw [map_smul,norm_smul,Real.norm_of_nonneg z.im_pos.le] at H
  have hi : z.im⁻¹ ≤ 2 / p.im := by
    rw [le_div_iff₀ p.im_pos,inv_mul_le_iff₀ z.im_pos]
    linarith
  have hc := slopeCost_nonneg gx gy p
  refine ((le_inv_mul_iff₀ z.im_pos).mpr H).trans ?_
  rw [← mul_assoc]
  gcongr

theorem segment_window (p : ℍ) (v : Plane) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ closedBall (0 : ℝ) r, ∃ z : ℍ,
      planeCoordinates z = planeCoordinates p + t • v ∧ dist p z ≤ 1 ∧ p.im ≤ 2 * z.im := by
  let f := fun t : ℝ => planeCoordinates p + t • v
  have hc : Continuous f := by unfold f; fun_prop
  have ho := planeCoordinates_open (ball p 1) isOpen_ball
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, f t ∈ planeCoordinates '' ball p 1 :=
    (hc.tendsto 0).eventually (ho.eventually_mem
      (by simpa [f] using mem_image_of_mem planeCoordinates (mem_ball_self
        (by norm_num : (0 : ℝ) < 1) (x := p))))
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, p.im < 2 * (f t).2 :=
    (isOpen_lt continuous_const (continuous_const.mul hc.snd)).eventually_mem
      (by simp [f,planeCoordinates]; linarith [p.im_pos])
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (h₁.and h₂)
  refine ⟨r/2,by positivity,?_⟩
  intro t ht
  obtain ⟨⟨z,hz,he⟩,h₂⟩ := h (closedBall_subset_ball (half_lt_self hr) ht)
  refine ⟨z,he,(dist_comm p z).trans_le (mem_ball.mp hz).le,?_⟩
  rw [← he] at h₂
  exact h₂.le

theorem segment_bound {g : Plane → ℝ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn upperPlane (fun v => (g v : ℂ)) gx gy)
    (p : ℍ) (hm : moment gx gy p ≠ ⊤) {v : Plane} (hv : basisDirection v) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ z : ℍ, planeCoordinates z = planeCoordinates p + t • v ∧
      ∀ (n : ℕ) (w : ℝ) (hw : 0 < w),
      ‖fieldAverage (truncation n hw) (g ∘ planeCoordinates) z -
        fieldAverage (truncation n hw) (g ∘ planeCoordinates) p‖ ≤
        2 / p.im * slopeCost gx gy p * (1 + w ^ 2)⁻¹ * ‖t‖ := by
  obtain ⟨r,hr,hr'⟩ := segment_window p v
  have hg : LocallyIntegrableOn g upperPlane volume := Complex.reCLM.locallyIntegrableOn_comp h.1
  filter_upwards [closedBall_mem_nhds (0 : ℝ) hr] with t ht
  obtain ⟨z,hz,_⟩ := hr' t ht
  refine ⟨z,hz,?_⟩
  intro n w hw
  let x := fun s : ℝ => planeCoordinates p + s • v
  let F := weightedMean (truncation n hw) g
  let f := F ∘ x
  let L := 2 / p.im * slopeCost gx gy p * (1 + w ^ 2)⁻¹
  have H (s : ℝ) (hs : s ∈ closedBall (0 : ℝ) r) :
      DifferentiableAt ℝ f s ∧ ‖deriv f s‖ ≤ L := by
    obtain ⟨q,he,hq,hq'⟩ := hr' s hs
    have hd : HasFDerivAt F (fderiv ℝ F (planeCoordinates q)) (planeCoordinates q) :=
      (weightedMean_derivative (truncation n hw) hg q).differentiableAt.hasFDerivAt
    have hx : HasDerivAt x v s := by
      simpa only [one_smul,x] using
        ((hasDerivAt_id' s).smul_const v).const_add (planeCoordinates p)
    have hd' : HasDerivAt f (fderiv ℝ F (planeCoordinates q) v) s :=
      hd.comp_hasDerivAt_of_eq s hx he
    exact ⟨hd'.differentiableAt,hd'.deriv.symm ▸ basis_slope n hw h p q hq hm hq' hv⟩
  have Ht := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (H s hs).1) (fun s hs => (H s hs).2) (convex_closedBall _ _)
    (mem_closedBall_self hr.le) ht
  rw [← weightedMean_actual _ hg,← weightedMean_actual _ hg,hz]
  simpa only [f,F,x,L,Function.comp_apply,zero_smul,add_zero,sub_zero] using Ht

end WP.V5.Spectral.PlanarCutoffs.TimeOne
