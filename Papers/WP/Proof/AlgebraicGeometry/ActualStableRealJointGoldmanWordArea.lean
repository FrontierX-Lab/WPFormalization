import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanProbeVelocity

/-! The marked trace determinant with no moving length or logarithm derivatives. -/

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

local notation "e₀" => horizontal (WP.dimension g n)
local notation "r₀" => SmoothCurves.rotation (WP.dimension g n) (horizontal (WP.dimension g n))

def wordJacobian (u : V → Raw) (x : V) (j : Fin d₀) : ℝ :=
  let b := (leftProbe F j).b
  let c := (rightProbe F j).b
  wordFilter D u x j b c - twistRead F j (u x) * wordFilter D u x j b b

def wordScale (v : Raw) (j : Fin d₀) : ℝ :=
  let b := (leftProbe F j).b
  traceProbe (cuff D j (toMarkedClass v)) (D.axis j).deck b b v * traceScale F v j

theorem word_scale_pos (v : Raw) (j : Fin d₀) : 0 < wordScale F v j :=
  mul_pos (raw_ratio F j v).1 (scale_pos F v j)

theorem word_area (h : SmoothTraces u x) (j : Fin d₀) :
    let b := (leftProbe F j).b
    let l := cuff D j (toMarkedClass (u x))
    wordJacobian F u x j = traceProbe l (D.axis j).deck b b (u x) * traceArea F u x j := by
  let b := (leftProbe F j).b
  let c := (rightProbe F j).b
  let A (v : Word) (z : V) :=
    traceProbe (cuff D j (toMarkedClass (u z))) (D.axis j).deck b v (u z)
  let W := twistRead F j ∘ u
  let w := waistHamilton D u x j
  have he : A c = W * A b := by
    funext z
    exact (div_mul_cancel₀ (A c z) (raw_ratio F j (u z)).1.ne').symm
  have ha : DifferentiableAt ℝ (A b) x :=
    (probe_smooth_traces h (length_smooth_traces F h j) _ _ _).differentiableAt one_ne_zero
  have hw : DifferentiableAt ℝ W x := (twist_smooth F h j).differentiableAt one_ne_zero
  have hd : fderiv ℝ (A c) x w = W x * fderiv ℝ (A b) x w +
      A b x * fderiv ℝ W x w := by
    rw [he, (hw.hasFDerivAt.mul ha.hasFDerivAt).fderiv]
    rfl
  have hk (v) : fderiv ℝ (A v) x w = wordFilter D u x j b v := probe_velocity F h j b v
  have ht : fderiv ℝ W x w = traceArea F u x j := trace_area_direction F j
  rw [hk, hk, ht] at hd
  exact sub_eq_iff_eq_add'.mpr hd

theorem word_jacobian (h : SmoothTraces u x) (j : Fin d₀) (hd : d₀ = 1) :
    wordJacobian F u x j = wordScale F (u x) j * fnJacobian (intrinsicFN F) (Z₀) x := by
  have he := word_area F h j
  dsimp only at he
  rw [he, line_trace_area F h j hd, ← mul_assoc]
  rfl

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
