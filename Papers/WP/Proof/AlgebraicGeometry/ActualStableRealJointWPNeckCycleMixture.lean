import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleMixed

/-! At each parameter only finitely many terms contribute. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


variable {I : Type} (e : I ↪ ℕ) {E : Type} (w : E → I → ℝ) (c : I → ℂ)

theorem mixture_regular [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (h : ∀ i, ContDiffAt ℝ 1 (fun y => w y i) x) {j : I} (hj : 1 < w x j) :
    ContDiffAt ℝ 1 (fun y => mixture e (w y) c) x := by
  have hv : ∀ᶠ y in 𝓝 x, 1 ≤ w y j :=
    ((h j).continuousAt.eventually (lt_mem_nhds hj)).mono fun _ h' => h'.le
  refine ContDiffAt.congr_of_eventuallyEq
    (f := fun y => ∑ i ∈ before e (e j+1), coeff e (w y) i • c i) ?_
    (hv.mono fun y hy => mixture_eq e _ _ hy)
  refine ContDiffAt.sum fun i _ => ?_
  have hw : ContDiffAt ℝ 1 (fun y => allocation e (w y) i) x := by
    refine ContDiffAt.mul (turn_prod _ (fun z j => 1 - activate (w z j)) (fun j => ?_)) ?_
    · exact contDiffAt_const.sub ((activate_smooth.of_le (by simp)).contDiffAt.comp x (h j))
    exact ((portion_smooth _).of_le (by simp)).comp x (h i)
  exact (hw.mul (h i)).smul contDiffAt_const

theorem mixture_continuous [TopologicalSpace E] {x : E}
    (h : ∀ i, ContinuousAt (fun y => w y i) x) {j : I} (hj : 1 < w x j) :
    ContinuousAt (fun y => mixture e (w y) c) x := by
  have hv : ∀ᶠ y in 𝓝 x, 1 ≤ w y j :=
    ((h j).eventually (lt_mem_nhds hj)).mono fun _ h' => h'.le
  refine ContinuousAt.congr_of_eventuallyEq
    (f := fun y => ∑ i ∈ before e (e j+1), coeff e (w y) i • c i) ?_
    (hv.mono fun y hy => mixture_eq e _ _ hy)
  suffices ∀ i, ContinuousAt (fun y => coeff e (w y) i • c i) x by fun_prop
  intro i
  have hw : ContinuousAt (fun y => allocation e (w y) i) x := by
    unfold allocation
    refine ContinuousAt.mul ?_ ?_
    · have h' (k : I) : ContinuousAt (fun y => 1 - activate (w y k)) x :=
        continuousAt_const.sub (activate_smooth.continuous.continuousAt.comp (h k))
      fun_prop
    exact (portion_smooth _).continuousAt.comp (h i)
  exact (hw.mul (h i)).smul continuousAt_const

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
