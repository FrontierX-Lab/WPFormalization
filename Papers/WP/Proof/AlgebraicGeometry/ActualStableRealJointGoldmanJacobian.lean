import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAgreement

/-! Parametrized periods as real plane integrals and the determinant of the trace density. -/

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


def domain := Complex.measurableEquivRealProd ⁻¹'
  (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

def density (B H : Square → Mat) (p : ℂ) := flux B H (Complex.measurableEquivRealProd p)

theorem surface_eq {B H : Square → Mat} (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H) :
    surface B H = ∫ t, domain.indicator (density B H) t := by
  have hm : MeasurableSet domain :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage Complex.measurableEquivRealProd.measurable
  have hi : IntegrableOn (flux B H) (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
      (volume.prod volume) :=
    (flux_continuous hB hH).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [integral_indicator hm]
  unfold domain density
  rw [Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding, show (volume : Measure (ℝ × ℝ)) =
      volume.prod volume from rfl, setIntegral_prod _ hi]
  simp_rw [surface,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

local notation "β₀" => Physical.Liouville.beta

theorem trace_jacobian (t : ℝ) (a b : ℂ) (L : ℂ →L[ℝ] ℂ) (p : PSL2) :
    trace (act p (β₀ t a (L 1))) (act p (β₀ t b (L Complex.I))) -
    trace (act p (β₀ t a (L Complex.I))) (act p (β₀ t b (L 1))) =
      L.det * traceWedge (β₀ t a) (β₀ t b) := by
  have he : L.det = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
    rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply,mul_comm]
  rw [trace_act,trace_act,he,traceWedge]
  simp only [Physical.Liouville.beta,trace_pair]
  simp
  ring

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
