import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutResidue

/-! The oriented integral of the angular form on actual transverse circles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight

open WP.External.TopPairing

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealModel d)}
    {L : OpenComplexLineFrames C}
    (w : Weight L) (s : OpenLineSection L) (D : OpenComplexLineConnection C L)
    {i : I} {x : RealModel d} {ε : ℝ}

open Metric MeasureTheory
open scoped Real

theorem shrinking_circles {f : ℂ → ℝ} {b : ℝ}
    (hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt f z)
    (hf : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 b)) :
    Tendsto (fun r => ∫ t in (0 : ℝ)..2 * π, f (circleMap 0 r t))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * π * b)) := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t, ContinuousAt f (circleMap 0 r t) ∧
      ‖f (circleMap 0 r t)‖ ≤ ‖b‖ + 1 := by
    obtain ⟨ρ, hρ, h'⟩ := Metric.mem_nhdsWithin_iff.mp
      (hc.and (hf.norm.eventually (gt_mem_nhds (lt_add_one ‖b‖))))
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hρ)] with r hr hlt t
    have hn : ‖circleMap 0 r t‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
    have hm := h' (a := circleMap 0 r t) ⟨by rwa [mem_ball, dist_zero_right, hn],
      norm_pos_iff.mp (hn.symm ▸ hr : 0 < ‖circleMap 0 r t‖)⟩
    exact ⟨hm.1, hm.2.le⟩
  have ht (t : ℝ) : Tendsto (fun r => circleMap 0 r t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply Metric.tendsto_nhdsWithin_nhdsWithin.mpr
    intro δ hδ
    refine ⟨δ, hδ, ?_⟩
    intro r hr hd
    refine ⟨norm_pos_iff.mp ?_, ?_⟩
    · rw [norm_circleMap_zero, abs_of_pos hr]
      exact hr
    · rwa [dist_zero_right, norm_circleMap_zero, ← Real.norm_eq_abs, ← dist_zero_right]
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := 2 * π) (f := fun _ => b)
    (F := fun r t => f (circleMap 0 r t)) (fun _ => ‖b‖ + 1)
    (h.mono fun r hr => (show Continuous (f ∘ circleMap 0 r) from
      continuous_iff_continuousAt.mpr fun t =>
        (hr t).1.comp (continuous_circleMap _ _).continuousAt).aestronglyMeasurable)
    (h.mono fun r hr => Eventually.of_forall fun t _ => (hr t).2)
    intervalIntegrable_const (Eventually.of_forall fun t _ => hf.comp (ht t))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hlim

include w in
theorem angle_period {q : ℂ → RealModel d} (hq : ContDiff ℝ ∞ q)
    (hx : q 0 ∈ C.chart i) (he : s.coord i ∘ q =ᶠ[𝓝 (0 : ℂ)] id) :
    Tendsto (fun r => ∫ t in (0 : ℝ)..2 * π,
      angle s D i ((q ∘ circleMap 0 r) t) ![deriv (q ∘ circleMap 0 r) t])
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let v := fun z => fderiv ℝ q z (Complex.I * z)
  let f := fun z => angle s D i (q z) ![v z]
  have hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt f z := by
    have hi := hq.continuous.continuousAt.tendsto.eventually ((C.chartOpen i).eventually_mem hx)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (he.and hi),
      self_mem_nhdsWithin] with z hz hn
    have h₁ := (w.angle_smooth s D hz.2 (hz.1.trans_ne hn)).continuousAt.comp
      (hq.continuous.continuousAt (x := z))
    have h₂ : ContinuousAt v z :=
      (hq.continuous_fderiv (by simp)).continuousAt.clm_apply
        (continuousAt_const.mul continuousAt_id)
    let P := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := RealModel d) (F := ℝ) (0 : Fin 1)
    apply ((P.symm.continuous.continuousAt.comp h₁).clm_apply h₂).congr
    exact Eventually.of_forall fun y => congrArg (fun m => m ![v y]) (P.apply_symm_apply _)
  have hm := shrinking_circles hc (angle_disk s D hq hx he)
  rw [mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0)] at hm
  refine hm.congr' (Eventually.of_forall fun r => ?_)
  apply intervalIntegral.integral_congr
  intro t _
  have hd := ((hq.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_circleMap 0 r t)).deriv
  dsimp only
  rw [hd, mul_comm _ Complex.I]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight
