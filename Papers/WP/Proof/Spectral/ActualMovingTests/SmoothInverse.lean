import Papers.WP.Proof.Spectral.ActualMovingTests.SmoothCoordinate
import Papers.WP.Proof.Spectral.ActualMovingTests.GlobalInverse
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving
open scoped Topology

/-- C-infinity of the SAME true global inverse on x>1. No endpoint
regularity of a raw totalization is asserted. -/
lemma globalInverseCoordinate_contDiffOn (b : HuangMultiplier) :
    ContDiffOn ℝ (⊤:ℕ∞) (globalInverseCoordinate b) (Ioi 1) := by
  have hpos : ∀ x : ℝ, 1<x → 0 < globalInverseCoordinate b x := by
    intro x hx
    have hi := globalInverseCoordinate_spec b hx.le
    by_contra hn
    have hz : globalInverseCoordinate b x=0 := le_antisymm (le_of_not_gt hn) hi.1
    rw [hz,coordinate_zero] at hi
    linarith [hi.2]
  let e : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := coordinate b
      invFun := globalInverseCoordinate b
      source := Ioi 0
      target := Ioi 1
      map_source' := fun _ ht => coordinate_gt_one b ht
      map_target' := fun _ hx => hpos _ hx
      left_inv' := fun _ ht => globalInverseCoordinate_coordinate b ht.le
      right_inv' := fun _ hx => (globalInverseCoordinate_spec b hx.le).2
      open_source := isOpen_Ioi
      open_target := isOpen_Ioi
      continuousOn_toFun := (coordinate_continuous b).continuousOn
      continuousOn_invFun := (globalInverseCoordinate_continuousOn b).mono Ioi_subset_Ici_self }
  intro x hx
  have ht := hpos x hx
  have hF := (coordinate_hasDerivAt_pos b ht).differentiableAt.hasDerivAt
  have hc : ContDiffAt ℝ (⊤:ℕ∞) (coordinate b) (globalInverseCoordinate b x) :=
    ((coordinate_contDiffOn_pos b) _ ht).contDiffAt (Ioi_mem_nhds ht)
  have hh := e.contDiffAt_symm_deriv (coordinate_derivative_lower_bound b ht).2.ne' hx hF hc
  exact hh.contDiffWithinAt

#print axioms globalInverseCoordinate_contDiffOn
end WP.V5.Spectral.ActualMovingTests
