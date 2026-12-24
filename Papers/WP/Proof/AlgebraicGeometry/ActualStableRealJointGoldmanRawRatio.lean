import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPositiveJacobian

/-! Two intrinsic trace coordinates on the unnormalized marked family. -/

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

theorem raw_probe (l : ℝ) (a b c : Word) (u v : Raw)
    (h : toMarkedClass u = toMarkedClass v) :
    traceProbe l a b c v = traceProbe l a b c u := by
  apply congrArg (traceFilter _)
  funext k
  have hc := trace_same_class u v h (b * (a ^ k * c * (a ^ k)⁻¹))
  simpa only [probeSequence, map_mul, map_pow, map_inv] using
    congrArg (fun r => (Real.exp l ^ k) ^ 2 * r) hc

def waistRead (D : ReferencePants G P g) (j : Fin d₀) (v : Raw) : ℝ :=
  traceSquare (v.val.hom (D.axis j).deck)

include F in
theorem waist_read (j : Fin d₀) (v : Raw) :
    waistRead D j v = 2 + 2 * Real.cosh (cuff D j (toMarkedClass v)) := by
  let Q := leftProbe F j
  let q := toMarkedClass v
  have he : toMarkedClass (Q.normalizedRep q) = q := (Q.normalized q).choose_spec.1
  rw [waistRead, trace_same_class _ _ he, normalized_waist, trace_project, trace_diagonal]
  have hm := Real.cosh_two_mul (cuff D j q / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hm
  rw [hm]
  linarith only [Real.cosh_sq_sub_sinh_sq (cuff D j q / 2)]

def twistRead (j : Fin d₀) (v : Raw) : ℝ :=
  let Q := leftProbe F j
  let R := rightProbe F j
  let l := cuff D j (toMarkedClass v)
  let A c := traceProbe l (D.axis j).deck Q.b c v
  A R.b / A Q.b

theorem raw_ratio (j : Fin d₀) (v : Raw) :
    let l := cuff D j (toMarkedClass v)
    0 < traceProbe l (D.axis j).deck (leftProbe F j).b (leftProbe F j).b v ∧
      upperSquare (leftProbe F j) (rightProbe F j) (toMarkedClass v) = twistRead F j v := by
  let Q := leftProbe F j
  have he : toMarkedClass v = toMarkedClass (Q.normalizedRep (toMarkedClass v)) :=
    (Q.normalized _).choose_spec.1.symm
  have h := probe_ratio F j (toMarkedClass v)
  dsimp only at h
  rw [raw_probe _ _ _ _ _ _ he, raw_probe _ _ _ _ _ _ he] at h
  exact h

theorem twist_positive (j : Fin d₀) (v : Raw) : 0 < twistRead F j v :=
  (raw_ratio F j v).2 ▸ upper_square_pos (probes_around F j).1.1 _

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
