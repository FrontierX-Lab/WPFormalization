import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideGate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnPlot

/-! Short length coordinates seen in every effective re-marked chart. -/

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

theorem distance_moved (i j : Fin n) (b : B₀) (w : curves P i j) :
    ∃ v : curves P i j, ∀ y : C₀, distance (move P 0 (U) b y) v.val = distance y w.val := by
  obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective b
  change mappingClassOf P M₀ a = b at ha
  subst b
  let e := act i j a.val (((M₀).geometric_mem _).mp a.property).1
  refine ⟨e w,fun y => ?_⟩
  obtain ⟨σ,rfl⟩ := Quot.exists_rep y
  change distance (move P 0 (U) _ (toMarkedClass σ)) _ = distance (toMarkedClass σ) _
  have h : move P 0 (U) (mappingClassOf P M₀ a) (toMarkedClass σ) =
      toMarkedClass (P := P) (L := 0) ⟨precompose P 0 a σ,(U).admissible a σ⟩ :=
    (U).on_representatives a σ
  rw [h]
  change distance _ (reindex a.val w.val) = _
  obtain ⟨d,_,_,_,he⟩ := w.property
  rw [← he]
  change physicalLength (σ.val.hom (a.val.symm (a.val d))) = physicalLength (σ.val.hom d)
  rw [MulEquiv.symm_apply_apply]

theorem gate_reads (D : ReferencePants R₀ P g) (k : J₀) (hk : BasedWaist D k i j)
    (b : B₀) (x : C₀) (hx : gate D i j (move P 0 (U) b x) ≠ 0)
    (w : curves P i j) (hw : distance x w.val ≤ 1 / 8) :
    ∃ l : J₀, l ≠ k ∧ ∀ y : C₀, cuff D l (move P 0 (U) b y) = distance y w.val := by
  obtain ⟨v,hv⟩ := distance_moved i j b w
  obtain ⟨l,hl⟩ := gate_lists D _ hx v ((hv x).trans_le hw)
  refine ⟨l,fun e => different hk v (e ▸ hl),fun y => ?_⟩
  rw [← distance_cuff,hl,hv]

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
