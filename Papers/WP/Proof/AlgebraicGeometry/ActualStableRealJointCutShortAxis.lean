import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckFiniteWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsCurveCrossings
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.LocalAxialFrame
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives
import Papers.WP.Proof.Local.BorderedSource.ReferenceNonperipheralAxes

/-! Local displacement control on an actual varying cuff. -/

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


private theorem shift_axis (f : PSL2) (hf : IsAxial f) (u z : ℍ)
    (hu : u ∈ axisSet f) (hz : z ∈ axisSet f) :
    ∃ k : ℤ, dist u (f ^ k • z) ≤ dist u (f • u) := by
  obtain ⟨a, ha, L, hL, ht⟩ := hf
  rw [axisSet_eq_range f a ha L hL ht] at hu hz
  obtain ⟨r, rfl⟩ := hu
  obtain ⟨t, rfl⟩ := hz
  refine ⟨⌊(r - t) / L⌋, ?_⟩
  rw [ParabolicCut.psl_zpow_smul_axis f a L ht, ht, ha.dist_eq, ha.dist_eq,
    Real.dist_eq, Real.dist_eq]
  have h₁ := (le_div_iff₀ hL).mp (Int.floor_le ((r - t) / L))
  have h₂ := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((r - t) / L))
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  linarith

theorem compact_near_axis {Z : Type*} [TopologicalSpace Z] {f : Z → PSL2} {p : Z}
    (hf : ContinuousAt f p) (hp : IsAxial (f p)) :
    ∃ R : ℝ, ∀ᶠ y in 𝓝 p, ∀ z ∈ axisSet (f y),
      ∃ k : ℤ, dist UpperHalfPlane.I (f y ^ k • z) ≤ R := by
  obtain ⟨L, hL, he, hs⟩ := exists_continuousAt_axial_SL_lift (f p) hp
  let B := L ∘ f
  have hB : ContinuousAt B p := hL.comp hf
  have h₀ : (B p : PSL2) = f p := he
  have h₁ : ∀ᶠ y in 𝓝 p, (B y : PSL2) = f y := hf.tendsto.eventually hs
  have h₂ : IsAxial (B p : PSL2) := h₀.symm ▸ hp
  obtain ⟨z, hz⟩ : (axisSet (B p : PSL2)).Nonempty := by
    obtain ⟨a, ha, l, hl, ht⟩ := h₂
    rw [axisSet_eq_range _ a ha l hl ht]
    exact range_nonempty a
  obtain ⟨u, hu, _, hs'⟩ := axial_point_continuous_local_in_family hB h₂ z hz
  let r y := dist UpperHalfPlane.I (u y) + dist (u y) (f y • u y)
  have hr : ContinuousAt r p :=
    (continuousAt_const.dist hu).add (hu.dist (hf.smul hu))
  refine ⟨r p + 1, ?_⟩
  filter_upwards [h₁, hs', hr.eventually (gt_mem_nhds (lt_add_one (r p)))] with y h hy hr' z hz
  rw [h] at hy
  obtain ⟨k, hk⟩ := shift_axis _ hy.1 _ z hy.2 hz
  exact ⟨k, (dist_triangle _ (u y) _).trans ((add_le_add le_rfl hk).trans hr'.le)⟩

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
