import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideRotate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistCircle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGoldmanTwinWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalIntegralCuffShoreWords

/-! Integral twists permute the excluded words and fix the list of pants cuffs. -/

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

theorem project_conjugate (b d : D₀) : project (b * d * b⁻¹) = project d :=
  (show project d = project (b * d * b⁻¹) from Quot.sound ⟨b,Or.inl rfl⟩).symm

theorem reindex_cuff (j : J₀) (k : ℤ) (f : MulAut (D₀))
    (hf : NativeIntegralCuffWords (D := D) j k f) (i : J₀) :
    reindex f (project (D.axis i).deck) = project (D.axis i).deck := by
  by_cases hj : j = i
  · subst j
    have hm := (D.sides i).edgeLeft (seamWord (D.sides i)).property
    change project (f (D.axis i).deck) = _
    exact congrArg project (hf.1 ⟨_,hm⟩)
  obtain ⟨a,b,_,_,_,_,hh⟩ := GoldmanTwins.words D i
  obtain ⟨u,hu⟩ := hh j hj
  let d := (D.axis i).deck
  have hd : d ∈ ({d,a,b} : Set (D₀)) := by simp
  rw [← project_conjugate u (D.axis i).deck]
  change project (f (u * d * u⁻¹)) = project (u * d * u⁻¹)
  rcases hu with hl|hr
  · exact congrArg project (hf.1 ⟨_,hl d hd⟩)
  exact (congrArg project (nativeIntegralCuffWords_right j k f hf ⟨_,hr d hd⟩)).trans
    (project_conjugate _ _)

theorem reindex_listed (j : J₀) (k : ℤ) (f : MulAut (D₀))
    (hf : NativeIntegralCuffWords (D := D) j k f) (w : allClasses R₀) :
    listed D (reindex f w) ↔ listed D w := by
  constructor
  · rintro ⟨i,hi⟩
    have hi' := (reindex_cuff j k f hf i).trans hi
    exact ⟨i, (reverse_reindex f _).symm.trans
      ((congrArg (reindex f.symm) hi').trans (reverse_reindex f w))⟩
  rintro ⟨i,rfl⟩
  exact ⟨i,(reindex_cuff j k f hf i).symm⟩


end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
