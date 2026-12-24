import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMarkedCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorReversal

/-! The actual oriented Goldman pairing and all its marked lifts in every pointed type. -/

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


theorem marked_pairing (hn : 0 < n)
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2)) :
    ∃ (σ : PositiveInternalCuffLengths g n → X₀) (hσ : WaistSection D σ),
      ∀ (j : Fin d₀) (R : Cut D j) (hp : ∀ b ∈ ends R, ForwardEnd P b),
      (ends R).length = n →
      ∀ (u : V → Raw) (x : V) (hu : Regular u x) (v w : V),
      cuffPairing (sectionFN F hσ) (BorderedWP.toMarkedClass ∘ u) x v w =
        surfaceFunctional hu R (fun b hb => (hp b hb).peripheral) w v := by
  obtain ⟨H,e,ho,hH,he,h⟩ := cuff_reversal D
  let κ : Raw → Raw := fun r => ⟨_,reversal_admissible P H e hH ho he r⟩
  have hκ (r : Raw) (b) : (κ r).val.hom b = reflectingPSL (r.val.hom (e b)) := rfl
  choose A ha hc using fun j => marked_cut D j hP
  refine ⟨_,mid_section (intrinsicFN F) e κ hκ,?_⟩
  intro j R hp hl u x hu v w
  rw [centred_cuff]
  exact (centred_surface F e κ hκ h he hn A ha hc (j := j) hu v w).trans
    (pointed_recut hn hu (A j) (ha j) (hc j) R hp hl v w)


end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
