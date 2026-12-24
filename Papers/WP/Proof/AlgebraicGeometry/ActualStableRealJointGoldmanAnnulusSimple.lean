import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusMarked
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuffNamedSideGerm
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives

/-! The physical side data force a simple projected axis on one period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "Disk" => Metric.ball (0 : ℂ) 1
variable (S T : SL(2, ℝ)) (F₀ F : ℍ ≃ₜ ℍ) {b : ℍ}

open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open scoped Real
open WP.V5.Local.Joint
variable {G : SurfaceGroup} {a : PSLAxis G} (s : CutSides a)

include s in
theorem axis_injective : InjOn (projection G ∘ a.axis) (Ico 0 a.period) := by
  intro x hx y hy hh
  obtain ⟨d, hd⟩ := (projection_eq_iff G (a.axis x) (a.axis y)).mp hh
  have hm : d ∈ wallStabilizer a := by
    rcases s.simpleLifts d with h | h
    · exact (disjoint_left.mp h ⟨y, rfl⟩ ⟨_, ⟨x, rfl⟩, hd⟩).elim
    exact h
  rw [s.edgeCyclic] at hm
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
  change (a.deck : PSL2) ^ k • a.axis x = a.axis y at hd
  rw [WP.V5.Local.ParabolicCut.psl_zpow_smul_axis _ _ _ a.translates] at hd
  have he := a.isometry.injective hd
  rcases lt_trichotomy k 0 with h | h | h
  · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith only [mul_le_mul_of_nonneg_right hk a.period_pos.le, hx.2, hy.1, he]
  · simpa [h] using he
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  linarith only [mul_le_mul_of_nonneg_right hk a.period_pos.le, hx.1, hy.2, he]

theorem axis_adjacent :
    ∀ᶠ z : ℍ in 𝓝 (a.axis 0),
      z ∈ FN.axisWall a ∪ componentRegion a s.left ∪ componentRegion a s.right := by
  obtain ⟨U, ho, hu, hs⟩ := actual_simple_cuff_named_side_germ s (axis_injective s)
    (a.axis 0) ⟨0, rfl⟩
  exact Filter.mem_of_superset (ho.mem_nhds hu) hs

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
