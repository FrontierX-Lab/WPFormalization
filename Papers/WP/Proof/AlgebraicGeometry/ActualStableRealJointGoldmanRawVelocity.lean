import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRawRatio

/-! First variations of the actual waist and twist using squared word traces. -/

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

open scoped MatrixGroups UpperHalfPlane ComplexConjugate Real
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open Function.Periodic
local notation "I₀" => Complex.I
local notation "SL₂" => SL(2, ℝ)

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {v : E → BorderedWP.MarkedRepresentation P L}

include F in
theorem waist_velocity (h : SmoothTraces v p) (j : Fin d₀) (d : E) :
    fderiv ℝ (waistRead D j ∘ v) p d =
      2 * Real.sinh (cuff D j (toMarkedClass (v p))) *
        fderiv ℝ (cuff D j ∘ BorderedWP.toMarkedClass ∘ v) p d := by
  let l := cuff D j ∘ BorderedWP.toMarkedClass ∘ v
  have hl : DifferentiableAt ℝ l p :=
    (length_smooth_traces F h j).differentiableAt one_ne_zero
  have he : waistRead D j ∘ v = (fun t => 2 + 2 * Real.cosh t) ∘ l :=
    funext fun z => waist_read F j (v z)
  have ht := (((Real.hasDerivAt_cosh (l p)).const_mul 2).const_add 2).comp_hasFDerivAt
    p hl.hasFDerivAt
  rw [he, ht.fderiv]
  rfl

theorem twist_smooth (h : SmoothTraces v p) (j : Fin d₀) :
    ContDiffAt ℝ 1 (twistRead F j ∘ v) p := by
  have hl := length_smooth_traces F h j
  exact (probe_smooth_traces h hl _ _ _).div (probe_smooth_traces h hl _ _ _)
    (raw_ratio F j (v p)).1.ne'

theorem twist_velocity (h : SmoothTraces v p) (j : Fin d₀) (d : E) :
    fderiv ℝ (fun z => raw (intrinsicFN F) (toMarkedClass (v z)) j) p d =
      (twistRead F j (v p))⁻¹ * fderiv ℝ (twistRead F j ∘ v) p d / 2 := by
  let w := twistRead F j ∘ v
  have hw : DifferentiableAt ℝ w p := (twist_smooth F h j).differentiableAt one_ne_zero
  have he : (fun z => raw (intrinsicFN F) (toMarkedClass (v z)) j) =
      (fun t => Real.log t / 2) ∘ w := by
    funext z
    rw [raw, intrinsic_angle, (raw_ratio F j (v z)).2]
    rfl
  have ht := ((Real.hasDerivAt_log (twist_positive F j (v p)).ne').div_const 2).comp_hasFDerivAt
    p hw.hasFDerivAt
  rw [he, ht.fderiv]
  change ((twistRead F j (v p))⁻¹ / 2) * fderiv ℝ (twistRead F j ∘ v) p d = _
  ring

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
