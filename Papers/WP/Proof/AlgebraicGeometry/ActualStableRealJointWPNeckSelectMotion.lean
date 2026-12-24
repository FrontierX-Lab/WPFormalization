import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNodeRemote

/-! Diagonal selection on the displacement scale in a fixed affine neighbourhood. -/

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
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable


open Metric Brody WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
local notation "SL₂" => SL(2, ℝ)
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
variable {I : Type} (l : Ultrafilter I)
local notation "L" => (l : Filter I)
local notation "l₀" => (thinFilter l : Filter (ℝ × I))

theorem select_motion {X : Scheme.{0}} (a : I → ℍ → Point X) (p : Point X)
    (s : I → Subgroup SL₂)
    (h : ∀ b : ℝ, 0 < b → ∃ (v : I → ℍ) (d : ∀ j, s j),
      Converges (fun j => a j (v j)) L p ∧
      ∀ᶠ j in L, basicMotion (s j) (d j) ∧ dist (v j) ((d j : SL₂) • v j) < 2 * b) :
    ∃ (v : ℝ × I → ℍ) (d : ∀ j : ℝ × I, s j.2),
      Converges (fun j => a j.2 (v j)) l₀ p ∧
      (∀ᶠ j in l₀, basicMotion (s j.2) (d j)) ∧
      Tendsto (fun j => dist (v j) ((d j : SL₂) • v j)) l₀ (𝓝 0) := by
  have hh (b : ℝ) : ∃ (v : I → ℍ) (d : ∀ j, s j), 0 < b →
      Converges (fun j => a j (v j)) L p ∧
      ∀ᶠ j in L, basicMotion (s j) (d j) ∧ dist (v j) ((d j : SL₂) • v j) < 2 * b := by
    by_cases hb : 0 < b
    · obtain ⟨v,d,hv⟩ := h b hb
      exact ⟨v,d,fun _ => hv⟩
    exact ⟨fun _ => UpperHalfPlane.I, fun _ => 1, fun hr => (hb hr).elim⟩
  choose u c hu using hh
  let v (j : ℝ × I) := u j.1 j.2
  let d (j : ℝ × I) := c j.1 j.2
  refine ⟨v,d,thin_converges l (fun r hr => (hu r hr).1),?_,?_⟩
  · apply thin_event
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (hu b hb).2.mono fun _ hj => hj.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (thin_radius l)
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  apply thin_event
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (hu b hb).2.mono fun _ hj => hj.2.le


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
