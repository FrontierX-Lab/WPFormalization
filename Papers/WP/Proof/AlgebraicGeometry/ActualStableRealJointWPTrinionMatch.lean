import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPClassField
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTrinion

/-! For a labelled trinion the physical and algebraic stabilizers are both trivial. -/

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


open WPSource BorderedWP.TraceCoordinates

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val 3}
  {D : ReferencePants G P 0} {L : Fin 3 → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)
  {M : GeometricMarkingGroup P} (C : BorderedWP.InversePrecompositionAction P L M)

local notation "k₀" => Spec (CommRingCat.of ℂ)

include F in
theorem trinion_marked : Subsingleton (BorderedWP.MarkedClass P L) := by
  have _ : IsEmpty (Fin (pantsDimension 0 3)) := by
    rw [show pantsDimension 0 3 = 0 by decide]
    infer_instance
  have _ : Subsingleton (FNCoordinateSpace 0 3) := by unfold FNCoordinateSpace; infer_instance
  exact ⟨fun x y => F.chart.injective (Subsingleton.elim _ _)⟩

include F in
def trinion_identification (x : BorderedWP.MarkedClass P L) : Identification 0 C where
  proj _ _ := BorderedWP.forgetMarking P L x
  classify Y Z _ _ := by
    let T := actualStableTrinion_isTerminal (𝟙 k₀)
    exact ⟨fun _ => ⟨T.from Y ≫ inv (T.from Z)⟩, fun _ => rfl⟩
  realize y := by
    let _ := trinion_marked F
    let _ := actual_pants_mappingClass_subsingleton D M
    let Y := originalRelativeTrinionStableFamily (𝟙 k₀)
    let T := actualStableTrinion_isTerminal (𝟙 k₀)
    refine ⟨Y, actualStableTrinionFamily_smooth (𝟙 k₀) Y,
      congrArg _ (Subsingleton.elim x y), ⟨Equiv.ofBijective (fun _ => 𝟙 Y) ?_⟩⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨1, T.hom_ext _ a⟩⟩

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
