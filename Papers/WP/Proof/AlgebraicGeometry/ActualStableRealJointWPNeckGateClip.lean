import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckGateInteger

/-! Normalize all remaining twist coordinates without changing the gate or the chosen phase. -/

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

theorem integer_bound (x y : ℝ) (hy : 0 < y) : ∃ k : ℤ, |x + k * y| ≤ y := by
  refine ⟨-⌊x / y⌋, ?_⟩
  have hu := (le_div_iff₀ hy).mp (Int.floor_le (x / y))
  have hl := (div_lt_iff₀ hy).mp (Int.lt_floor_add_one (x / y))
  rw [Int.cast_neg,abs_le]
  constructor <;> linarith

theorem integer_raw (i : J₀) (k : ℤ) (y : C₀) (l : J₀) :
    raw (intrinsicFN F) (waistTurn F i k y) l =
      raw (intrinsicFN F) y l + if l = i then (k : ℝ) * cuff D i y else 0 := by
  rw [waistTurn_change F (intrinsicFN F)]
  exact congrArg (fun p => p.2 l) (waistTurn_chart (intrinsicFN F) i k y)

theorem gate_clip (p q : Fin n) (x : C₀) (j : J₀) :
    ∃ b : B₀, (∀ y, gate D p q (move P 0 (U) b y) = gate D p q y) ∧
      (∀ y i, cuff D i (move P 0 (U) b y) = cuff D i y) ∧
      (∀ y, raw (intrinsicFN F) (move P 0 (U) b y) j = raw (intrinsicFN F) y j) ∧
      ∀ i, i ≠ j → |raw (intrinsicFN F) (move P 0 (U) b x) i| ≤ cuff D i x := by
  suffices hh : ∀ A : Finset J₀, j ∉ A →
      ∃ b : B₀, (∀ y, gate D p q (move P 0 (U) b y) = gate D p q y) ∧
        (∀ y i, cuff D i (move P 0 (U) b y) = cuff D i y) ∧
        (∀ y, raw (intrinsicFN F) (move P 0 (U) b y) j = raw (intrinsicFN F) y j) ∧
        ∀ i ∈ A, |raw (intrinsicFN F) (move P 0 (U) b x) i| ≤ cuff D i x by
    obtain ⟨b,hb,hc,he,hh⟩ := hh (Finset.univ.erase j) (Finset.notMem_erase _ _)
    exact ⟨b,hb,hc,he,fun i hi => hh i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)⟩
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    have h1 (y : C₀) : move P 0 (U) 1 y = y := (U).action.one_smul _
    exact ⟨1,by simp [h1]⟩
  | @insert i A hi ih =>
    intro hj
    rw [Finset.mem_insert,not_or] at hj
    obtain ⟨hj',hj''⟩ := hj
    obtain ⟨b,hb,hc,he,hm⟩ := ih hj''
    have hp : 0 < cuff D i x := ((F.chart x).property i).trans_eq (chart_length F x i)
    obtain ⟨k,hk⟩ := integer_bound (raw (intrinsicFN F) (move P 0 (U) b x) i) _ hp
    obtain ⟨a,ha⟩ := waistTurn_integer F i k
    have h (y : C₀) :
        move P 0 (U) (a*b) y = waistTurn F i k (move P 0 (U) b y) :=
      ((U).action.mul_smul a b y).trans (ha _).symm
    refine ⟨a*b,fun y => ?_,fun y l => ?_,fun y => ?_,?_⟩
    · rw [h,gate_integer,hb]
    · rw [h,waistTurn_cuff,hc]
    · rw [h,integer_raw,ite_eq_right hj',add_zero,he]
    intro l hl
    rw [h,integer_raw,hc]
    rcases Finset.mem_insert.mp hl with rfl|hl
    · rwa [ite_eq_left rfl]
    rw [ite_eq_right (show l ≠ i from fun e => hi (e ▸ hl)),add_zero]
    exact hm _ hl


end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
