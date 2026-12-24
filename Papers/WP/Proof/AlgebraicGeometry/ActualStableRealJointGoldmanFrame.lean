import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMass

/-! A tile uses the adjoint frame and the differential of the actual disk coordinate. -/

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


def framed (φ : S.Index → Model d₀ × ℂ → ℝ) (B : V → Square → Mat)
    (l : S.Index) (U : Set ℂ) (q : ℂ → ℂ) : Prop :=
  ∀ p ∈ U, ∃ r : PSL2, ∀ v : V, ∀ w : ℂ,
    part (B v) (Complex.measurableEquivRealProd w) (Complex.measurableEquivRealProd p) =
      act r (deformation J₀ (φ l) (c₀ v) (c₀ x, q p) (fderiv ℝ q p w))

def wt (l : S.Index) (p : ℂ) :=
  letI := S.finite
  S.cover.weight l l (c₀ x, p)

def values (φ : S.Index → Model d₀ × ℂ → ℝ) (v w : V) (l : S.Index) (p : ℂ) :=
  letI := S.finite
  traceDensity S.cover φ (c₀ v) (c₀ w) l p

theorem coordinate_eq {B : V → Square → Mat} {l : S.Index} {U : Set ℂ} {q : ℂ → ℂ}
    (h : framed S φ B l U q) (v w : V) (z : ℂ) (hz : z ∈ U) :
    density (B v) (B w) z * wt S l (q z) =
      (fderiv ℝ q z).det * values S φ v w l (q z) := by
  let _ := S.finite
  obtain ⟨r,hr'⟩ := h z hz
  have hx : Complex.measurableEquivRealProd 1 = e := by
    simp [Complex.measurableEquivRealProd_apply,e]
  have hy : Complex.measurableEquivRealProd Complex.I = j := by
    simp [Complex.measurableEquivRealProd_apply,j]
  rw [density,flux,← hx,← hy,hr',hr',hr',hr',values,traceDensity,wt]
  unfold deformation beltrami
  rw [trace_jacobian]
  ring

theorem values_integrable
    (h : letI := S.finite; Hyperbolic S.curvature φ)
    (v w : V) (l : S.Index) : Integrable (values S φ v w l) := by
  let _ := S.finite
  exact Hyperbolic.trace_integrable h _ _ _ (S.integrable _ _ _)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
