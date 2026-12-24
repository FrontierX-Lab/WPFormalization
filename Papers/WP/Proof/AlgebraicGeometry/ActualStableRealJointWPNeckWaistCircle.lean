import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTurn

/-! A normalized integer turn is a genuine Dehn twist and descends to a circle on moduli. -/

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


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
variable {g n : ℕ} {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D E : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D 0)
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P 0
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "I₀" => Fin d₀

theorem waistTurn_integer (i : I₀) (k : ℤ) :
    ∃ b : MappingClass P (actualGeometricMarkingGroup P),
      ∀ x : X₀, waistTurn F i k x =
        move P 0 (actualBorderedInversePrecompositionAction P 0 _) b x := by
  let Z := actualZeroSliceIdentification P
  let M := actualGeometricMarkingGroup P
  let C := actualBorderedInversePrecompositionAction P 0 M
  obtain ⟨a,_,ha⟩ := exists_original_measured_integral_cuff_action
    (.ofClassical F) Z M C i k
  refine ⟨mappingClassOf P M a⁻¹,fun x => ?_⟩
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
  change toMarkedClass ρ = x at hρ
  subst x
  apply F.chart.injective
  apply Subtype.ext
  rw [waistTurn_chart]
  have hv := congrArg Subtype.val (ha ρ)
  rw [← chart_length F,F.actualLength]
  rw [zsmul_eq_mul] at hv
  exact hv.symm

theorem waistTurn_periodic (i : I₀) (x : X₀) :
    Function.Periodic (fun t : ℝ => forgetMarking P 0 (waistTurn F i t x)) 1 := by
  intro t
  obtain ⟨b,hb⟩ := waistTurn_integer F i 1
  rw [Int.cast_one] at hb
  dsimp only
  rw [waistTurn_add,hb]
  let C := actualBorderedInversePrecompositionAction P 0 (actualGeometricMarkingGroup P)
  exact ((C.orbit_fibres _ _).mpr ⟨b,rfl⟩).symm

def waistCircle (i : I₀) (t : AddCircle (1 : ℝ)) (x : X₀) : BorderedWP.Moduli P 0 :=
  (waistTurn_periodic F i x).lift t

theorem waistCircle_coe (i : I₀) (t : ℝ) (x : X₀) :
    waistCircle F i (t : AddCircle (1 : ℝ)) x =
      forgetMarking P 0 (waistTurn F i t x) :=
  (waistTurn_periodic F i x).lift_coe t

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
