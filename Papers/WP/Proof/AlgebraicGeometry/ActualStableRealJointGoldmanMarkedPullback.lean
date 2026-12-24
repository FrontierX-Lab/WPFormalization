import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMarkedCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorReversal

/-! One marked chart suffices to read the geometric pairing on the whole smooth locus. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} (F : ClassicalFNCoordinates D 0)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P 0 M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P 0
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P 0}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P 0}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


open WP.V5.Local.ConformalWitness.ScreenedFiniteCap


open Reflection Filling.Developing.Mirror
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal


theorem marked_pullback [Countable (MappingClass P M)] (hn : 0 < n)
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    (j : Fin d₀) (R : Cut D j) (hp : ∀ b ∈ ends R, ForwardEnd P b)
    (hl : (ends R).length = n) (J : Identification g C)
    (α : Idx → V → Alt d₀ 2)
    (hread : ∀ i, ∀ x ∈ smoothOpen hr i, ∃ (u : V → Raw) (hu : Regular u x),
      (∀ᶠ z in 𝓝 x, ∃ r, J.proj ((domains hr).curve i (complexify _ z)) r =
        forgetMarking P 0 (toMarkedClass (u z))) ∧
      ∀ v w, α i x ![v, w] =
        surfaceFunctional hu R (fun a ha => (hp a ha).peripheral) w v) :
    ∃ (σ : PositiveInternalCuffLengths g n → X₀) (hσ : WaistSection D σ),
      CuffPullback (hr := hr) (sectionFN F hσ) J α := by
  obtain ⟨H,e,ho,hH,he,h⟩ := cuff_reversal D
  let κ : Raw → Raw := fun r => ⟨_,reversal_admissible P H e hH ho he r⟩
  have hκ (r : Raw) (b) : (κ r).val.hom b = reflectingPSL (r.val.hom (e b)) := rfl
  choose A ha hc using fun j => marked_cut D j hP
  refine ⟨_,_,centred_pullback F C e κ hκ h he hn A ha hc j J α ?_⟩
  intro i x hx
  obtain ⟨u,hu,hh,hv⟩ := hread i x hx
  exact ⟨u,hu,hh,fun v w => (hv v w).trans
    (pointed_recut hn hu R hp hl (A j) (ha j) (hc j) v w)⟩


end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
