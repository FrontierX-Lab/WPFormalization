import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnalyticWaist

/-! Analyticity of positive twist ratios and the trace Jacobian. -/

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

theorem analytic_shift {b : E → ℝ} {f : E → ℕ → ℝ}
    (hb : AnalyticAt ℝ b p) (hf : ∀ k, AnalyticAt ℝ (fun z => f z k) p) (k : ℕ) :
    AnalyticAt ℝ (fun z => traceShift (b z) (f z) k) p :=
  (hf (k + 1)).sub (hb.mul (hf k))

theorem analytic_filter {q : E → ℝ} {f : E → ℕ → ℝ}
    (hq : AnalyticAt ℝ q p) (hf : ∀ k, AnalyticAt ℝ (fun z => f z k) p) :
    AnalyticAt ℝ (fun z => traceFilter (q z) (f z)) p :=
  analytic_shift (hq.pow 3) (analytic_shift (hq.pow 2) (analytic_shift hq
    (analytic_shift (analyticAt_const (v := (1 : ℝ))) hf))) 0

theorem analytic_probe (h : AnalyticTraces v p) {l : E → ℝ} (hl : AnalyticAt ℝ l p)
    (a b c : Word) : AnalyticAt ℝ (fun z => traceProbe (l z) a b c (v z)) p := by
  have he : AnalyticAt ℝ (Real.exp ∘ l) p := analyticAt_rexp.comp hl
  unfold traceProbe
  apply analytic_filter he
  intro j
  apply (((he.pow j).pow 2).mul (h (b * (a ^ j * c * (a ^ j)⁻¹)))).congr
  exact Eventually.of_forall fun z => by
    simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, probeSequence, map_mul, map_pow,
      map_inv]

theorem analytic_twist (h : AnalyticTraces v p) (j : Fin d₀) :
    AnalyticAt ℝ (twistRead F j ∘ v) p := by
  have hl := analytic_length F h j
  exact (analytic_probe h hl _ _ _).div (analytic_probe h hl _ _ _)
    (raw_ratio F j (v p)).1.ne'

theorem analytic_area (h : AnalyticTraces u x) (j : Fin d₀) :
    AnalyticAt ℝ (fun z => traceArea F u z j) x := by
  have ha : AnalyticAt ℝ (waistRead D j ∘ u) x := h (D.axis j).deck
  have hb := analytic_twist F h j
  exact ((analytic_direction ha e₀).mul (analytic_direction hb r₀)).sub
    ((analytic_direction ha r₀).mul (analytic_direction hb e₀))

theorem analytic_scale (h : AnalyticTraces v p) (j : Fin d₀) :
    AnalyticAt ℝ (fun z => traceScale F (v z) j) p :=
  (analyticAt_const.mul (Real.analyticAt_sinh.comp (analytic_length F h j))).mul
    (analytic_twist F h j)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
