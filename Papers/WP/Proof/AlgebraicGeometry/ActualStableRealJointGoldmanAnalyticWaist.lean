import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourWordValues

/-! Analyticity of the actual length on an analytic squared-trace family. -/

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

def AnalyticTraces (v : E → Raw) (p : E) : Prop :=
  ∀ b : Word, AnalyticAt ℝ (fun z => traceSquare ((v z).val.hom b)) p

theorem analytic_traces_of_lifts (h : ∀ (a : Word) (A : E → SL₂),
    (∀ᶠ z in 𝓝 p, proj (A z) = (v z).val.hom a) →
      AnalyticAt ℝ (fun z => Matrix.trace (A z).val ^ 2) p) : AnalyticTraces v p := by
  intro a
  choose A hA using fun z => QuotientGroup.mk_surjective ((v z).val.hom a)
  apply (h a A (Eventually.of_forall hA)).congr
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [← show proj (A z) = (v z).val.hom a from hA z, trace_project]

include F in
theorem analytic_length (h : AnalyticTraces v p) (j : Fin d₀) :
    AnalyticAt ℝ (cuff D j ∘ BorderedWP.toMarkedClass ∘ v) p := by
  let l := cuff D j ∘ BorderedWP.toMarkedClass ∘ v
  have hl (z) : 0 < l z := ((F.chart _).property j).trans_eq (chart_length F _ j)
  have hc : AnalyticAt ℝ (Real.cosh ∘ l) p := by
    have he : Real.cosh ∘ l = fun z => (waistRead D j (v z) - 2) / 2 := by
      funext z
      rw [waist_read F]
      change Real.cosh (l z) = (2 + 2 * Real.cosh (l z) - 2) / 2
      ring
    rw [he]
    exact ((h (D.axis j).deck).sub analyticAt_const).div_const
  have hu : (Real.cosh ∘ l) p ∈ Ioi 1 := Real.one_lt_cosh.mpr (hl p).ne'
  apply ((Real.analyticAt_arcosh hu).comp hc).congr
  exact Eventually.of_forall fun z => Real.arcosh_cosh (hl z).le

theorem analytic_direction {k : E → ℝ} (h : AnalyticAt ℝ k p) (w : E) :
    AnalyticAt ℝ (fun z => fderiv ℝ k z w) p :=
  ((ContinuousLinearMap.apply ℝ ℝ w).analyticAt _).comp h.fderiv

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
