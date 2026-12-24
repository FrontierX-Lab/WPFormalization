import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Integral

/-! Differentiation on a complex line times a parameter space, using the compact
support of the full differential as a uniform dominating bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : E)

def push (f : E × ℂ → ℝ) (x : E) := ∫ z, f (x, z)

omit [NormedSpace ℝ E] in
theorem integrable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : E × ℂ → W} (h : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun z => g (x, z)) := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : E × ℂ)).mp
    (show IsCompact (tsupport g) from hs).isBounded
  have hi : Continuous (fun z => g (x, z)) := h.comp (continuous_const.prodMk continuous_id)
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero
    (hi.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r))
  intro z hz
  by_contra hne
  have hh := hr (subset_closure (show (x, z) ∈ Function.support g from hne))
  rw [mem_closedBall, dist_zero_right] at hh hz
  exact hz ((norm_snd_le (x, z)).trans hh)

include hf hc

theorem derivative :
    HasFDerivAt (fun p : E × ℂ => push f p.1)
      (∫ z, fderiv ℝ f (x, z)) (x, 0) := by
  let g := fderiv ℝ f
  have hg : Continuous g := hf.continuous_fderiv (by simp)
  have hgc : HasCompactSupport g := hc.fderiv ℝ
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : E × ℂ)).mp
    (show IsCompact (tsupport g) from hgc).isBounded
  let B := closedBall (0 : ℂ) (r + 1)
  let b := B.indicator (fun _ => C)
  have hb : Integrable b := (continuous_const.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℂ) (r + 1))).integrable_indicator measurableSet_closedBall
  let T (p : E × ℂ) (z : ℂ) := p + (0, z)
  have he : (fun p : E × ℂ => push f p.1) = fun p => ∫ z, f (T p z) := by
    funext p
    unfold push
    rw [← integral_add_left_eq_self (fun z => f (p.1, z)) p.2]
    apply integral_congr_ae
    filter_upwards with z
    rw [show T p z = (p.1, p.2 + z) from Prod.ext (add_zero _) rfl]
  have ht (z : ℂ) : T (x, 0) z = (x, z) := by simp [T]
  have hd : HasFDerivAt (fun p => ∫ z, f (T p z)) (∫ z, g (T (x, 0) z)) (x, 0) := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun p z => f (T p z)) (F' := fun p z => g (T p z))
      (ball_mem_nhds _ zero_lt_one) _ _ _ _ hb
    · filter_upwards with z
      intro p _
      exact (hf.differentiable (by simp) _).hasFDerivAt.comp p
        ((hasFDerivAt_id p).add_const (0, z))
    · filter_upwards with p
      exact (hf.continuous.comp (show Continuous (T p) by unfold T; fun_prop)).aestronglyMeasurable
    · simp only [ht]
      exact integrable x hf.continuous hc
    · simp only [ht]
      exact (integrable x hg hgc).aestronglyMeasurable
    · filter_upwards with z
      intro p hp
      by_cases hz : z ∈ B
      · rw [show b z = C from Set.indicator_of_mem hz _]
        exact hC _
      rw [show b z = 0 from Set.indicator_of_notMem hz _]
      suffices g (T p z) = 0 by simp [this]
      by_contra hne
      have hh := hr (subset_closure (show T p z ∈ Function.support g from hne))
      rw [mem_closedBall, dist_zero_right] at hh
      have h₁ : ‖p.2 + z‖ ≤ r := (norm_snd_le (T p z)).trans hh
      rw [mem_ball, dist_eq_norm] at hp
      have h₂ := (norm_snd_le (p - (x, 0))).trans_lt hp
      simp only [Prod.snd_sub, sub_zero] at h₂
      apply hz
      rw [mem_closedBall, dist_zero_right]
      have h₃ := norm_sub_le (p.2 + z) p.2
      rw [add_sub_cancel_left] at h₃
      exact h₃.trans (add_le_add h₁ h₂.le)
  rw [he]
  simpa only [ht] using hd

theorem commute (u : E) (v : ℂ) :
    fderiv ℝ (push f) x u = ∫ z, fderiv ℝ f (x, z) (u, v) := by
  have hd := derivative hf hc x
  have hx := hd.comp (f := ContinuousLinearMap.inl ℝ E ℂ) x
    (ContinuousLinearMap.inl ℝ E ℂ).hasFDerivAt
  have hv := (integrable x (hf.continuous_fderiv (by simp)) (hc.fderiv ℝ))
  have he := (ContinuousLinearMap.apply ℝ ℝ (u, v)).integral_comp_comm hv
  have hp : DifferentiableAt ℝ (push f) x := hx.differentiableAt
  have hh := hp.hasFDerivAt.comp (f := ContinuousLinearMap.fst ℝ E ℂ) (x, (0 : ℂ))
    (ContinuousLinearMap.fst ℝ E ℂ).hasFDerivAt
  exact (congrArg (fun L : E × ℂ →L[ℝ] ℝ => L (u, v)) (hh.unique hd)).trans he.symm

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
