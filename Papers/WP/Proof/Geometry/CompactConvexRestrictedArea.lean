import Papers.WP.Proof.Geometry.ActualCompactConvexBoundaryOneSkeleton
import Math.Geometry.PoincareAreaBasic

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)

/-- The original restricted canonical area is the Poincare volume of this SAME K.
No finiteness of the whole ambient quotient area is assumed. -/
theorem canonicalArea_eq_volume_fundamentalDomain (hInv : Invariant Γ C) (hc : IsClosed C) :
    canonicalArea Γ C univ = volume (fundamentalDomain Γ C o) := by
  rw [canonicalArea_univ Γ C hInv hc,
    area_eq_volume_dirichletLift Γ o _ (imageDomain_closed Γ C hInv hc).measurableSet,
    fundamentalDomain_eq_lift Γ C o hInv]

/-- The original center lies in a true open set of K, of positive Poincare area. -/
theorem volume_fundamentalDomain_pos (ho : o ∈ interior C) :
    0 < volume (fundamentalDomain Γ C o) := by
  have hoK := center_interior_fundamentalDomain Γ C o ho
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o hoK
  exact lt_of_lt_of_le (WP.Geometry.HyperbolicArea.volume_ball_pos_lt_top o r hr).1
    (measure_mono (hball.trans interior_subset))

theorem canonicalArea_pos (hInv : Invariant Γ C) (hc : IsClosed C) (ho : o ∈ interior C) :
    0 < canonicalArea Γ C univ := by
  rw [canonicalArea_eq_volume_fundamentalDomain Γ C o hInv hc]
  exact volume_fundamentalDomain_pos Γ C o ho

theorem canonicalArea_lt_top (hInv : Invariant Γ C) (hc : IsClosed C)
    (hQ : IsCompact (imageDomain Γ C)) : canonicalArea Γ C univ < ⊤ := by
  rw [canonicalArea_univ Γ C hInv hc]
  exact hQ.measure_lt_top

omit [IsCancelSMul Γ ℍ] in
theorem volume_fundamentalDomain_lt_top (hInv : Invariant Γ C) (hQ : IsCompact (imageDomain Γ C)) :
    volume (fundamentalDomain Γ C o) < ⊤ :=
  (fundamentalDomain_compact Γ C o hInv hQ).measure_lt_top

end WP.Geometry.HyperbolicModel.ConvexDomain
