import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRiemann

/-! Separatedness gives disjoint analytic coordinate neighborhoods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

variable [Smooth C.prestable.projection]

instance : T2Space (Surface hr C) := by
  apply t2Space_iff_nhds.mpr
  intro x y hxy
  let _ := C.prestable.proper
  obtain ⟨D, hx⟩ := covered hr C x
  obtain ⟨E, hy⟩ := covered hr C y
  obtain ⟨hz, hz'⟩ := coordinate_spec hr D hx
  obtain ⟨hw, hw'⟩ := coordinate_spec hr E hy
  let z := coordinate hr D x
  let w := coordinate hr E y
  have hn : E.point w ≠ D.point z :=
    fun h => hxy (Surface.ext (hz'.symm.trans (h.symm.trans hw')))
  have he := E.avoid D (ball_subset_closedBall hw) (isCompact_singleton (x := z))
    (Set.singleton_subset_iff.mpr (ball_subset_closedBall hz)) (by simpa using hn)
  obtain ⟨r, h₀, hk⟩ := (nhds_basis_closedBall).mem_iff.mp
    ((isOpen_ball.eventually_mem hw).and he)
  let K := closedBall w r
  have hm : K ⊆ ball (0 : ℂ) E.r := fun _ h => (hk h).1
  have hd := D.avoid E (ball_subset_closedBall hz) (isCompact_closedBall w r)
    (hm.trans ball_subset_closedBall) (fun _ h => Ne.symm ((hk h).2 z rfl))
  let U := {u : ℂ | u ∈ ball (0 : ℂ) D.r ∧ ∀ v ∈ K, D.point u ≠ E.point v}
  have hU : U ∈ 𝓝 z := (isOpen_ball.eventually_mem hz).and hd
  have hu := (diskChart hr C D).symm.image_mem_nhds (x := z) hz hU
  have hv := (diskChart hr C E).symm.image_mem_nhds (x := w) hw (closedBall_mem_nhds w h₀)
  have hp : (diskChart hr C D).symm z = x := (diskChart hr C D).left_inv hx
  have hq : (diskChart hr C E).symm w = y := (diskChart hr C E).left_inv hy
  rw [hp] at hu
  rw [hq] at hv
  refine ⟨_, hu, _, hv, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨u, hu', rfl⟩ ⟨v, hv', he'⟩
  apply hu'.2 v hv'
  exact (param_point hr D hu'.1).symm.trans
    ((congrArg Surface.point he'.symm).trans (param_point hr E (hm hv')))

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
