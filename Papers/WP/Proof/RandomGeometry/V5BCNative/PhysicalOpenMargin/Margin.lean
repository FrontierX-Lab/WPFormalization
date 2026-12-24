import Mathlib.Topology.MetricSpace.Isometry

/-! Strict geometric margin and the actual open restriction of a rooted
closed-ball isometry. All distances remain ambient distances. -/
noncomputable section
namespace WP.V5.Brownian.BC.PhysicalOpenMargin
open Metric

lemma negative_label_margin (L D r : ℝ) (hr : 0 < r)
    (hL : L < -6*r-2*D) :
    ∃ s : ℝ, r < s ∧ 0 < s ∧ L < -6*s-2*D := by
  refine ⟨(r+(-L-2*D)/6)/2, ?_, ?_, ?_⟩ <;> linarith

lemma ambient_ball_margin {X : Type*} [PseudoMetricSpace X]
    (x : X) (r s : ℝ) (z : X) (hz : z ∈ closedBall x r) :
    ball z (s-r) ⊆ ball x s := by
  intro w hw
  have h1 := dist_triangle w z x
  have h2 := mem_closedBall.mp hz
  have h3 := mem_ball.mp hw
  exact mem_ball.mpr (by linarith)

lemma closedBall_iso_dist_root {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) (s : ℝ) (hs : 0 ≤ s)
    (e : closedBall x s ≃ᵢ closedBall y s)
    (he : e ⟨x, by simpa using hs⟩ = ⟨y, by simpa using hs⟩)
    (z : closedBall x s) : dist (e z).val y = dist z.val x := by
  have h := e.dist_eq z ⟨x, by simpa using hs⟩
  simpa only [he, Subtype.dist_eq] using h

/-- The open restriction is literally the supplied closed-ball isometry,
not a newly selected isometry of the smaller ball. -/
def closedBall_iso_openBall {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) (s : ℝ) (hs : 0 ≤ s)
    (e : closedBall x s ≃ᵢ closedBall y s)
    (he : e ⟨x, by simpa using hs⟩ = ⟨y, by simpa using hs⟩) :
    ball x s ≃ᵢ ball y s where
  toFun z := ⟨(e ⟨z.val, (mem_ball.mp z.property).le⟩).val, by
    rw [mem_ball, closedBall_iso_dist_root x y s hs e he]
    exact mem_ball.mp z.property⟩
  invFun z := ⟨(e.symm ⟨z.val, (mem_ball.mp z.property).le⟩).val, by
    have hei : e.symm ⟨y, by simpa using hs⟩ = ⟨x, by simpa using hs⟩ := by
      rw [← he, e.symm_apply_apply]
    rw [mem_ball, closedBall_iso_dist_root y x s hs e.symm hei]
    exact mem_ball.mp z.property⟩
  left_inv z := by
    apply Subtype.ext
    change (e.symm (e ⟨z.val, (mem_ball.mp z.property).le⟩)).val = z.val
    exact congrArg (fun a : closedBall x s => a.val)
      (e.symm_apply_apply ⟨z.val, (mem_ball.mp z.property).le⟩)
  right_inv z := by
    apply Subtype.ext
    change (e (e.symm ⟨z.val, (mem_ball.mp z.property).le⟩)).val = z.val
    exact congrArg (fun a : closedBall y s => a.val)
      (e.apply_symm_apply ⟨z.val, (mem_ball.mp z.property).le⟩)
  isometry_toFun := Isometry.of_dist_eq fun z w =>
    e.dist_eq ⟨z.val, (mem_ball.mp z.property).le⟩ ⟨w.val, (mem_ball.mp w.property).le⟩

end WP.V5.Brownian.BC.PhysicalOpenMargin
