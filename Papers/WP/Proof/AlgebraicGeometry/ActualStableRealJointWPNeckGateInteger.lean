import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckGateClasses

/-! The outside gate is periodic for every cuff, without a length restriction. -/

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

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

open Leading.Fixed.Trinion.Walk
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicThin Axial Axial.Classification
variable {n : ℕ} {R₀ : CofiniteSurfaceGroup} {P : PeripheralSystem R₀.val n}
  (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Y" => BorderedWP.markedImage ρ
local notation "M" => markedReferenceDeckEquiv ρ
local notation "Γ" => linearGroup (Y)


open WP.Geometry.HyperbolicMargulis Axial.PrimitiveRoots FreeLoops

open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.MarkedPantsFamilyProposal
open BorderedWP.TraceCoordinates WP.V5.Local.MarkedReference
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
variable {g : ℕ}
local notation "X₀" => BorderedWP.MarkedRepresentation P 0


open WP.V5.Local.CoreMarking WP.V5.Local.ConformalWitness.ScreenedFiniteCap
namespace Outside

local notation "C₀" => BorderedWP.MarkedClass P 0
local notation "U₀" => BorderedWP.Moduli P 0
variable {i j : Fin n}

open Physical Physical.Surgery
local notation "J₀" => Fin (WP.dimension g n)


local notation "M₀" => actualGeometricMarkingGroup P
local notation "U" => actualBorderedInversePrecompositionAction P 0 M₀
local notation "B₀" => MappingClass P M₀

variable {D : ReferencePants R₀ P g} (F : ClassicalFNCoordinates D 0)

open Origin Origin.Observation

theorem gate_integer (p q : Fin n) (j : J₀) (k : ℤ) (x : C₀) :
    gate D p q (waistTurn F j k x) = gate D p q x := by
  let Z := actualZeroSliceIdentification P
  obtain ⟨a,hw,ha⟩ := exists_original_measured_integral_cuff_action
    (.ofClassical F) Z (M₀) (U) j k
  let E := act p q a.val (((M₀).geometric_mem _).mp a.property).1
  obtain ⟨ρ',hρ⟩ := Quot.exists_rep x
  change toMarkedClass ρ' = x at hρ
  let y := move P 0 (U) (mappingClassOf P (M₀) a⁻¹) (toMarkedClass ρ')
  have he : waistTurn F j k x = y := by
    rw [← hρ]
    apply F.chart.injective
    apply Subtype.ext
    rw [waistTurn_chart]
    have hv := congrArg Subtype.val (ha ρ')
    rw [← chart_length F,F.actualLength]
    rw [zsmul_eq_mul] at hv
    exact hv.symm
  rw [he]
  have hd (w : curves P p q) : distance y w.val = distance x (E w).val := by
    have h : y = toMarkedClass (P := P) (L := 0)
        ⟨precompose P 0 (a⁻¹) ρ',(U).admissible (a⁻¹) ρ'⟩ :=
      (U).on_representatives (a⁻¹) ρ'
    rw [h,← hρ]
    change distance _ w.val = distance _ (reindex a.val w.val)
    obtain ⟨d,_,_,_,hd⟩ := w.property
    rw [← hd]
    rfl
  unfold gate
  refine (finprod_congr (g := fun w : curves P p q => factor D x (E w).val) ?_).trans
    (finprod_comp_equiv E (f := fun w => factor D x w.val))
  intro w
  have hl : listed D (E w).val ↔ listed D w.val := reindex_listed j k a.val hw _
  unfold factor
  rw [hd,hl]


end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
