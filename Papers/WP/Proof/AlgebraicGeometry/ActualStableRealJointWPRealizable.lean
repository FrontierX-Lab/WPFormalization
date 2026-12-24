import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOrbitIdentification

/-! The actual marked representations whose filled complex curves have algebraic models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0


def Realizable (r : BorderedWP.MarkedRepresentation (P₀) 0) : Prop :=
  ∃ (Y : Physical.Object g n) (_ : Smooth Y.prestable.projection), UniformizedBy h Y r

theorem Realizable.change {r s : BorderedWP.MarkedRepresentation (P₀) 0} (hr : Realizable h r)
    (he : BorderedWP.toModuli r = BorderedWP.toModuli s) : Realizable h s := by
  obtain ⟨Y,hY,u,hu⟩ := hr
  obtain ⟨k,hk⟩ := (Filling.actual_moduli_iff h r s).mp he
  refine ⟨Y,hY,u.trans k,fun i => ?_⟩
  change k (u (Surface.marked h i)) = _
  rw [hu,hk]


end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
