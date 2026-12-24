import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReferenceSection

/-! Transport finite readouts and the twist equations back to the calibrated coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}
    {θ : RealModel (WP.dimension g n) → Fin (pantsDimension g n) → ℝ}


local notation "M₀" => BorderedWP.Moduli P L
variable {J : Identification g C} {H : BorderedWP.Moduli P L → ℝ}


open scoped ComplexConjugate
variable {a b : Fin (WP.dimension g n) → Pair P L}


def RatioReadout (f : V → ℝ) (m : V → X₀) (x : V) : Prop :=
  ∃ (s t : I₀ → Z → ℂ) (q : Model d₀ → ℂ),
    (∀ j, AnalyticAt ℂ (s j) (Δ x)) ∧ (∀ j, AnalyticAt ℂ (t j) (Δ x)) ∧
    AnalyticAt ℂ q (Δ x).2 ∧
    ∀ᶠ y in 𝓝 x, RealPeriods (measurements D m) (fun j z => raw F (m z) j) y ∧
      (∀ j, s j (Δ y) = (axisSquare (leftProbe F j) (m y) : ℂ) ∧
        t j (Δ y) = (entryRatio F j (m y) : ℂ)) ∧
      f y = 4 * Real.pi * (actionIntegral (Δ x).1 (fun j => complexLength (s j))
        (fun j => complexAngle (t j)) q (Δ y)).im

theorem ratio_readout {f : V → ℝ} (h : RatioReadout F f m x) :
    IntrinsicReadout F f (calibrated F ∘ m) x := by
  obtain ⟨s,t,q,hs,ht,hq,he⟩ := h
  have hl : measurements D (calibrated F ∘ m) = measurements D m := by
    funext j z
    exact congrFun (calibrated_waist F (m z)) j
  have ha : (fun j => axialDistance (leftProbe F j) (rightProbe F j) ∘ calibrated F ∘ m) =
      fun j z => raw F (m z) j := by
    funext j z
    change ((intrinsicFN F).chart (calibrated F (m z))).val.2 j = _
    rw [calibrated_chart]
    rfl
  refine ⟨s,t,q,hs,ht,hq,?_⟩
  filter_upwards [he] with y hy
  refine ⟨?_,fun j => ?_,hy.2.2⟩
  · rw [ProbePeriods,hl,ha]
    exact hy.1
  rw [Function.comp_apply,calibrated_axis,calibrated_upper]
  exact hy.2.1 j


theorem ratio_continuous {f : V → ℝ} (h : RatioReadout F f m x) :
    ContinuousAt m x :=
  (calibrated F).isInducing.continuousAt_iff.mpr
    (intrinsic_continuous F (ratio_readout F h))

theorem ratio_equations (hx : x ∈ smoothOpen hr i) {f : V → ℝ}
    (h : RatioReadout F f m x) (he : N.value i =ᶠ[𝓝 x] f) :
    N.Positive i x ∧ N.TwistEquations i x (coords F ∘ m) := by
  have hc : coords (intrinsicFN F) ∘ (calibrated F ∘ m) = coords F ∘ m := by
    funext y
    simp only [Function.comp_apply,coords,calibrated_chart]
  rw [← hc]
  exact intrinsic_equations F hx (ratio_readout F h) he

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
