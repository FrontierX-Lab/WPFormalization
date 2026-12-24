import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutShortMeets

/-! Locally uniform finiteness of short primitive classes. -/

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


theorem short_words (D : ReferencePants R₀ P g) :
    ∃ S : Set (D₀), S.Finite ∧ ∀ᶠ σ in 𝓝 ρ, ∀ d : D₀,
      IsAxial (d : PSL2) → (∀ c : D₀, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) →
        physicalLength (σ.val.hom d) < 1 / 2 → ∃ b : D₀, b * d * b⁻¹ ∈ S := by
  let l := classicalLift (Deck R₀.val) R₀.val.property.2
  let := classicalLift_discrete (Deck R₀.val) R₀.val.property.2
  let := classicalLift_free (Deck R₀.val) R₀.val.property.2
  choose S hS hW using (fun i => finite_near_cuff ρ (D.axis i).deck
    (marked_reference_axis_is_axial ρ l (D.axis i)))
  refine ⟨⋃ i, S i, Set.finite_iUnion hS, ?_⟩
  filter_upwards [eventually_all.mpr hW] with σ hw
  intro d hd hp hu
  obtain ⟨i,b,z,hz,hm⟩ := short_crosses σ D d hd hp hu
  obtain ⟨c,hc⟩ := hw i _ z hz hm
  exact ⟨c*b,mem_iUnion.mpr ⟨i, by simpa only [mul_inv_rev,mul_assoc] using hc⟩⟩

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
