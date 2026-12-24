import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleLevi

/-! From normalized primitives on the cut polygons to the physical Goldman agreement. -/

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

def PeriodCover (D : ReferencePants G P g) (φ : S.Index → Model d₀ × ℂ → ℝ)
    (hu : Regular u x) : Prop :=
  ∃ (p : V → Word → ℝ → Mat) (B : V → Word → Word → Square → Mat),
    (∀ v, pathData (u x) (velocity hu v) (p v) (B v)) ∧
    ∀ j : Fin d₀, ∃ (R : Cut D j) (s : ℝ), s * s = 1 ∧ ∀ w,
      ∃ Y, EndCondition (u x) (ends R) (velocity hu w) Y ∧ ∀ v,
        traceIntegral S φ v w =
          s * relativeFlux R (u x) (velocity hu v) Y (p v) (p w) (B v) (B w)

theorem agreement (hx : x ∈ smoothOpen hr i)
    (h : letI := S.finite
         Hyperbolic S.curvature φ) (hc : PeriodCover S D φ hu) (j : Fin d₀) :
    Agreement hr D N i hu j := by
  obtain ⟨p,B,hp,hR⟩ := hc
  obtain ⟨R,s,hs,hY⟩ := hR j
  refine ⟨R,s,hs,?_⟩
  intro w
  obtain ⟨Y,hy,he⟩ := hY w
  refine ⟨Y,hy,fun v => ?_⟩
  rw [levi_trace S hx h,he,relative_periods (hp v) (hp w)]

theorem detectors (Q : Pair P L) (hx : x ∈ smoothOpen hr i)
    (h : letI := S.finite
         Hyperbolic S.curvature φ) (hd : detected S φ) (hc : PeriodCover S D φ hu)
    (j : Fin d₀) :
    ∃ s : Finset (Word × Slot), ∀ v, (∀ k ∈ s,
      fderiv ℝ (fun z => Q.read k (toMarkedClass (u z))) x v = 0) → v = 0 :=
  Agreement.detectors hr Q (agreement S hx h hc j) (levi_positive S hx h hd)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
