import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCuspDensity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exact energy in the signed cusp strip. -/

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

def stripRegion (r : ℝ) : Set (ℝ × ℝ) := Ioi r ×ˢ Icc (0 : ℝ) 1

def stripFlux (a : ℝ × ℝ → ℂ) (p : ℝ × ℝ → PSL2) (z : ℝ × ℝ) : ℝ :=
  stripTrace (⟨z.1, z.2⟩ : ℂ) (a z) (p z)

def stripWeight (z : ℝ × ℝ) : ℝ := (z.1 ^ 2)⁻¹

theorem strip_integral {r : ℝ} (hr : 0 < r) :
    IntegrableOn stripWeight (stripRegion r) ∧
      (∫ z in stripRegion r, stripWeight z) = r⁻¹ := by
  have ht : -(2 : ℝ) < -1 := by norm_num
  have hpow : EqOn (fun s : ℝ => (s ^ 2)⁻¹) (fun t => t ^ (-(2 : ℝ))) (Ioi r) := by
    intro s hs
    dsimp
    rw [Real.rpow_neg (hr.trans hs).le, Real.rpow_two]
  have h₁ := (integrableOn_Ioi_rpow_of_lt ht hr).congr_fun hpow.symm measurableSet_Ioi
  have h₂ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have he : (∫ s in Ioi r, (s ^ 2)⁻¹) = r⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpow, integral_Ioi_rpow_of_lt ht hr]
    norm_num [Real.rpow_neg_one]
  have hw : (∫ s in Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
  constructor
  · have hm := Integrable.mul_prod h₁ h₂
    rw [Measure.prod_restrict] at hm
    simpa only [stripRegion, stripWeight, IntegrableOn, mul_one] using! hm
  refine Eq.trans ?_ he
  simpa only [stripWeight, stripRegion, hw, mul_one] using!
    (setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun s : ℝ => (s ^ 2)⁻¹) (fun _ : ℝ => (1 : ℝ)) (Ioi r) (Icc 0 1))

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
