import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPTrinionMatch

/-! Unconditional identification of the trinion class by the actual cuff pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


open WPSource Holonomy.Goldman.Periods

local notation "r₀" => (show 2 < 2 * 0 + 3 from by decide)

theorem trinion_current (c : DegreeTwo r₀) : RepresentsCurrent r₀ c 0 := by
  intro I _ a K _ _
  refine ⟨fun _ => 0, fun _ => trinion_vanish.elim _ _, ?_, ?_⟩
  · intro i S _ _
    exact Eventually.of_forall fun _ _ _ => EventuallyEq.rfl
  intro _ k e
  rw [show WP.dimension 0 3 = 0 from by decide] at e
  omega

theorem trinion_cuff_class (c : DegreeTwo r₀) : CuffClass r₀ c := by
  let P := actualWPPeripheral 0 3 r₀
  let M := actualGeometricMarkingGroup P
  let L : Fin 3 → ℝ := 0
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  let F := actualWPStableFN 0 3 r₀ L (fun _ => le_rfl)
  obtain ⟨O⟩ := actualWPStableMeasure_orbifold 0 3 r₀ L (fun _ => le_rfl)
  let q := O.centre 0
  refine ⟨_, zero_is_section F, trinion_identification F C q, 0, ?_, trinion_current c⟩
  intro i x hx
  refine ⟨fun _ => q, continuousAt_const, ?_, ?_⟩
  · filter_upwards [(smooth_open r₀ i).eventually_mem hx] with z hz
    exact ⟨hz.2, rfl⟩
  intro b
  filter_upwards with z v w
  let _ : IsEmpty (Fin (WP.dimension 0 3)) := by
    rw [show WP.dimension 0 3 = 0 from by decide]
    infer_instance
  rw [cuffPairing, Finset.sum_of_isEmpty]
  rfl

theorem trinion_wp : HasCuffClass r₀ (cohomologyData 0 3) := by
  rw [cohomologyData_stable r₀]
  exact stableData_cuff_class r₀ (trinion_cuff_class _)

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
