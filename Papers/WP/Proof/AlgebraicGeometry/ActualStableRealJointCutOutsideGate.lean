import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsidePants

/-! Cut out charts omitting a short primitive geodesic. -/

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


open Weak
open Classical in
def factor (D : ReferencePants R₀ P g) (x : C₀) (w : allClasses R₀) : ℝ :=
  if listed D w then 1 else rise (1 / 8) (distance x w)

def gate (D : ReferencePants R₀ P g) (i j : Fin n) (x : C₀) : ℝ :=
  ∏ᶠ w : curves P i j, factor D x w.val

theorem gate_local (D : ReferencePants R₀ P g) (i j : Fin n) (x : C₀) :
    ∃ T : Finset (curves P i j), ∀ᶠ y in 𝓝 x, (∀ w : curves P i j, distance y w.val < 1 / 2 → w
      ∈ T) ∧
      gate D i j y = ∏ w ∈ T, factor D y w.val := by
  obtain ⟨T,hT⟩ := nearby D i j x
  refine ⟨T,?_⟩
  filter_upwards [hT] with y hy
  refine ⟨hy,?_⟩
  apply finprod_eq_prod_of_mulSupport_subset
  intro w hw
  apply hy
  by_contra! h
  apply hw
  change factor D y w.val = 1
  unfold factor
  split
  · rfl
  exact rise_right (by norm_num) (by linarith)

theorem gate_nonneg (D : ReferencePants R₀ P g) (i j : Fin n) (x : C₀) :
    0 ≤ gate D i j x := by
  obtain ⟨T,hT⟩ := gate_local D i j x
  rw [hT.self_of_nhds.2]
  apply Finset.prod_nonneg
  intro w _
  unfold factor
  split
  · exact zero_le_one
  exact Real.smoothTransition.nonneg _

theorem gate_one (D : ReferencePants R₀ P g) (i j : Fin n) (x : C₀)
    (hh : ∀ w : curves P i j, distance x w.val < 1 / 2 → listed D w.val) :
    gate D i j x = 1 := by
  obtain ⟨T,hT⟩ := gate_local D i j x
  rw [hT.self_of_nhds.2]
  apply Finset.prod_eq_one
  intro w _
  unfold factor
  split
  · rfl
  next h =>
    have hh' := not_lt.mp (mt (hh w) h)
    exact rise_right (by norm_num) (by linarith)

theorem gate_lists (D : ReferencePants R₀ P g) (x : C₀) (hx : gate D i j x ≠ 0)
    (w : curves P i j) (hw : distance x w.val ≤ 1 / 8) : listed D w.val := by
  by_contra h
  apply hx
  obtain ⟨T,hT⟩ := gate_local D i j x
  rw [hT.self_of_nhds.2]
  have hf : factor D x w.val = 0 := by
    unfold factor
    rw [ite_eq_right h,rise_left (by norm_num) hw]
  exact Finset.prod_eq_zero (hT.self_of_nhds.1 w (by linarith)) hf

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
