import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTraceSmooth

/-! Squared traces recover all intrinsic FN coordinates without a continuity input. -/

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

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

local notation "SL₂" => SL(2, ℝ)
local notation "mD" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))
local notation "up" => ((0, 1, 0, 1) : Slot)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {l t : E → ℝ} {B : E → SL(2, ℝ)}

open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.Classification

variable {v : E → BorderedWP.MarkedRepresentation P L}

theorem angle_smooth_traces (h : SmoothTraces v p) (j : Fin d₀) :
    ContDiffAt ℝ 1 (fun z => raw (intrinsicFN F) (toMarkedClass (v z)) j) p := by
  let Q := leftProbe F j
  let R := rightProbe F j
  let q := BorderedWP.toMarkedClass ∘ v
  let y := Q.normalizedRep ∘ q
  let l := cuff D j ∘ q
  let f c z := traceProbe (l z) (D.axis j).deck Q.b c (y z)
  have hs (c) : ContDiffAt ℝ 1 (f c) p :=
    probe_smooth_traces (normalized_traces h Q) (length_smooth_traces F h j) _ _ c
  have hd : 0 < f Q.b p := (probe_ratio F j (q p)).1
  have hu : ContDiffAt ℝ 1 (fun z => upperSquare Q R (q z)) p := by
    apply ((hs R.b).div (hs Q.b) hd.ne').congr_of_eventuallyEq
    exact Eventually.of_forall fun z => (probe_ratio F j (q z)).2
  exact (hu.log (upper_square_pos (probes_around F j).1.1 (q p)).ne').div_const 2

theorem coordinates_smooth_traces (h : SmoothTraces v p) :
    ContDiffAt ℝ 1 (coords (intrinsicFN F) ∘ BorderedWP.toMarkedClass ∘ v) p := by
  let q := BorderedWP.toMarkedClass ∘ v
  have hl : ContDiffAt ℝ 1 (fun z => ((intrinsicFN F).chart (q z)).val.1) p := by
    refine contDiffAt_pi.mpr fun j => ?_
    apply (length_smooth_traces F h j).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => chart_length _ (q z) j
  have ht : ContDiffAt ℝ 1 (fun z => ((intrinsicFN F).chart (q z)).val.2) p :=
    contDiffAt_pi.mpr (angle_smooth_traces F h)
  exact split_smooth hl ht

theorem coordinates_of_trace_lifts (h : ∀ (a : Word) (A : E → SL₂),
    (∀ᶠ z in 𝓝 p, proj (A z) = (v z).val.hom a) →
      AnalyticAt ℝ (fun z => tr(A z) ^ 2) p) :
    ContDiffAt ℝ 1 (coords (intrinsicFN F) ∘ BorderedWP.toMarkedClass ∘ v) p :=
  coordinates_smooth_traces F (traces_of_lifts h)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
