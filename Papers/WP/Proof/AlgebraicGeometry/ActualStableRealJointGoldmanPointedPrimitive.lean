import Papers.WP.Proof.Geometry.CompactConvexNoParabolic
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceLiftCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAllEnds
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanNoncompactPrimitive

/-! Every real two-cocycle on a punctured reference group is exact. -/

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
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.ConvexDomain

theorem pointed_noncompact (P : PeripheralSystem G.val n) (hn : 0 < n) :
    ¬ CompactSpace (OrbitSurface (nativeSurfaceGroup (Deck G.val) G.val.property.2)) := by
  intro h
  let l := classicalLift (Deck G.val) G.val.property.2
  let := classicalLift_discrete (Deck G.val) G.val.property.2
  let := classicalLift_free (Deck G.val) G.val.property.2
  let _ : CompactSpace (OrbitSurface G.val) := h
  let _ : CompactSpace (TraceCoordinates.SLQuotient G.val l) :=
    (TraceCoordinates.liftHomeomorph G.val l).symm.compactSpace
  have hQ : IsCompact (imageDomain l.group univ) := by
    rw [imageDomain_univ]
    exact isCompact_univ
  have hnil := isEmpty_parabolicCuspClass l.group univ UpperHalfPlane.I
    (univInvariant l.group) univGeodesicallyConvex (mem_univ _) hQ
  exact hnil.false (peripheralCuspClass G.val l P ⟨0,hn⟩)

theorem pointed_primitive (P : PeripheralSystem G.val n) (hn : 0 < n)
    (f : Word → Word → ℝ) (hf : ∀ a b c, barBoundary f a b c = 0) :
    ∃ z : Word → ℝ, f = diff z :=
  noncompact_primitive (pointed_noncompact (G := G) P hn) f hf

theorem pointed_cup (hn : 0 < n) {ρ : Raw} {U W : Word → Mat}
    (hU : Cocycle ρ U) (hW : Cocycle ρ W) :
    ∃ z : Word → ℝ, cup ρ U W = diff z :=
  pointed_primitive P hn _ (cup_closed hU hW)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
