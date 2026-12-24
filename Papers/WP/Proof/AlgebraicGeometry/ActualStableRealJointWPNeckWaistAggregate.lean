import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeRegular

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
theorem aggregate_speed {I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x τ : X} (S : Finset I) {M R : X → ℝ} {w f : I → X → ℝ}
    (hm : M x ≠ 0) (he : ∀ᶠ y in 𝓝 x, M y = ∑ i ∈ S, w i y ∧
      R y = ∑ i ∈ S, w i y * f i y)
    (hw : ∀ i ∈ S, ContDiffAt ℝ 1 (w i) x)
    (hf : ∀ i ∈ S, ContDiffAt ℝ 1 (f i) x)
    (b : ℝ) (h : ∀ i ∈ S, fderiv ℝ (w i) x τ = 0 ∧ fderiv ℝ (f i) x τ = b) :
    fderiv ℝ (fun y => R y / M y) x τ = b := by
  have hd (i) (hi : i ∈ S) := ((hw i hi).differentiableAt one_ne_zero).hasFDerivAt
  have hd' (i) (hi : i ∈ S) := ((hf i hi).differentiableAt one_ne_zero).hasFDerivAt
  have hM : HasFDerivAt M (∑ i ∈ S, fderiv ℝ (w i) x) x :=
    (HasFDerivAt.fun_sum hd).congr_of_eventuallyEq (he.mono fun _ hy => hy.1)
  have hR : HasFDerivAt R
      (∑ i ∈ S, (w i x • fderiv ℝ (f i) x + f i x • fderiv ℝ (w i) x)) x :=
    (HasFDerivAt.fun_sum (fun i hi => (hd i hi).mul (hd' i hi))).congr_of_eventuallyEq
      (he.mono fun _ hy => hy.2)
  have hu : fderiv ℝ M x τ = 0 := by
    rw [hM.fderiv, _root_.sum_apply]
    exact Finset.sum_eq_zero fun i hi => (h i hi).1
  have hv : fderiv ℝ R x τ = M x * b := by
    rw [hR.fderiv, _root_.sum_apply, he.self_of_nhds.1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by
      simp [(h i hi).1, (h i hi).2]
  have hcM : ContDiffAt ℝ 1 M x := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ (he.mono fun _ hy => hy.1)
    exact ContDiffAt.sum hw
  have hcR : ContDiffAt ℝ 1 R x := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ (he.mono fun _ hy => hy.2)
    exact ContDiffAt.sum fun i hi => (hw i hi).mul (hf i hi)
  have hg : DifferentiableAt ℝ (fun y => R y / M y) x :=
    (hcR.div hcM hm).differentiableAt one_ne_zero
  let c := fun t : ℝ => x + t • τ
  have hc : HasDerivAt c τ 0 := by
    simpa [c] using (((hasDerivAt_id' (0 : ℝ)).smul_const τ).const_add x)
  have hc₀ : c 0 = x := by simp [c]
  have ht (f : X → ℝ) (hf : DifferentiableAt ℝ f x) :
      HasDerivAt (fun t => f (c t)) (fderiv ℝ f x τ) 0 := by
    have h' : HasFDerivAt f (fderiv ℝ f x) (c 0) := by rw [hc₀]; exact hf.hasFDerivAt
    exact h'.comp_hasDerivAt 0 hc
  have hq := (ht R hR.differentiableAt).div (ht M hM.differentiableAt) (by rwa [hc₀])
  rw [hc₀, hu, hv] at hq
  refine (ht _ hg).unique ?_
  convert hq using 1
  field_simp
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
