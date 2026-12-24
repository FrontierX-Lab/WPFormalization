import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleClip

/-! Continuity of the time average on open subsets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery

theorem clipped_continuous {Y : Type} [TopologicalSpace Y] (g : Y → ℂ) (b : Y → ℝ → Y)
    {y : Y} {k : ℕ} (hk : 0 < k)
    (hp : ∀ᶠ u in 𝓝 y, Periodic (b u) (k : ℝ) ∧
      ∀ t, ContinuousAt (fun w : Y × ℝ => g (b w.1 w.2)) (u,t)) :
    ContinuousAt (fun z => clip (timeMean (g ∘ b z))) y := by
  obtain ⟨U,hu,ho,hy⟩ := _root_.mem_nhds_iff.mp hp
  let F := fun w : Y × ℝ => g (b w.1 w.2)
  have hc : ContinuousOn (fun u => ∫ s in (0 : ℝ)..(k : ℝ), F (u,s)) U := by
    refine integral_continuousOn (by positivity) (fun u h t _ => ?_)
    exact (hu h).2 t
  have hf : ContinuousAt (fun u => timeMean (g ∘ b u)) y := by
    apply ((hc.continuousAt (ho.mem_nhds hy)).div_const ((k:ℝ):ℂ)).congr_of_eventuallyEq
    filter_upwards [hp] with u h
    have he : Continuous (g ∘ b u) := continuous_iff_continuousAt.mpr fun t =>
      (h.2 t).comp (f := fun s : ℝ => (u,s)) (by fun_prop)
    exact timeMean_eq he hk (fun a => congrArg g (h.1 a))
  exact clip_regular.continuous.continuousAt.comp (f := fun u => timeMean (g ∘ b u)) hf

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
