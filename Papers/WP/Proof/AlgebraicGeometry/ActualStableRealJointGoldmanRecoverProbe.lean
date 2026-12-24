import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRecoverSide

/-! The normalized probe reads the actual waist and both trinion scales. -/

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

theorem normalized_waist (j : Fin d₀) (q : X₀) :
    ((leftProbe F j).normalizedRep q).val.hom (D.axis j).deck =
      proj (mD (cuff D j q)) := by
  let Q := leftProbe F j
  let v := Q.normalizedRep q
  have hn : ActualMarkedFrickePairNormalized Q.a Q.b v := (Q.normalized q).choose_spec.2
  obtain ⟨s, _, hs, _, hu, _⟩ := hn
  have ha : v.val.hom (D.axis j).deck = proj (mD s) := by
    rw [← (probes_around F j).1.2.1]
    exact hu
  have he : physicalLength (proj (mD s)) = s :=
    (translationLength_diagonal _).trans (abs_of_pos hs)
  have h : cuff D j q = s := by
    rw [← chart_length F, ← show toMarkedClass v = q from (Q.normalized _).choose_spec.1,
      F.actualLength, ha, he]
  rw [h]
  exact ha

theorem left_unit (Q : Pair P L) (q : X₀) : upperSquare Q Q q = 1 := by
  let v := Q.normalizedRep q
  have hn : ActualMarkedFrickePairNormalized Q.a Q.b v := (Q.normalized q).choose_spec.2
  obtain ⟨_, B, _, hb, _, hh⟩ := hn
  change Holonomy.test up (v.val.hom Q.b) = _
  rw [show v.val.hom Q.b = proj B from hh, test_proj]
  change B 0 1 * B 0 1 = 1
  rw [← sq, ← sq_abs, hb, one_pow]

theorem angle_square_smooth {q : E → X₀} (j : Fin d₀)
    (ht : ContDiffAt ℝ 1 (fun z => raw (intrinsicFN F) (q z) j) p) :
    ContDiffAt ℝ 1 (fun z => upperSquare (leftProbe F j) (rightProbe F j) (q z)) p := by
  apply ((contDiffAt_const (c := (2 : ℝ))).mul ht).exp.congr_of_eventuallyEq
  refine Eventually.of_forall fun z => ?_
  change _ = Real.exp (2 * (((intrinsicFN F).chart (q z)).val.2 j))
  rw [intrinsic_angle, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log]
  exact upper_square_pos (probes_around F j).1.1 _

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
