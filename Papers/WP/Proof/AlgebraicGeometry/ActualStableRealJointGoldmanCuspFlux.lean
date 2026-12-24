import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCuspIntegral

/-! Gauge-independent trace flux of bounded Beltrami fields on an infinite end. -/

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

theorem strip_energy {r C : ℝ} (hr : 0 < r) {a : ℝ × ℝ → ℂ}
    (ha : AEStronglyMeasurable a (volume.restrict (stripRegion r)))
    (hb : ∀ᵐ z ∂volume.restrict (stripRegion r), ‖a z‖ ≤ C) (p : ℝ × ℝ → PSL2) :
    IntegrableOn (stripFlux a p) (stripRegion r) ∧
      (∫ z in stripRegion r, stripFlux a p z) =
        -2 * (∫ z in stripRegion r, ‖a z‖ ^ 2 * stripWeight z) ∧
      (∫ z in stripRegion r, stripFlux a p z) ∈ Icc (-(2 * C ^ 2) / r) 0 := by
  obtain ⟨hi, hw⟩ := strip_integral hr
  have hz (z : ℝ × ℝ) : 0 ≤ stripWeight z := by unfold stripWeight; positivity
  have h₁ : IntegrableOn (fun z => C ^ 2 * stripWeight z) (stripRegion r) :=
    hi.const_mul _
  have h₂ : ∀ᵐ z ∂volume.restrict (stripRegion r),
      ‖‖a z‖ ^ 2 * stripWeight z‖ ≤ C ^ 2 * stripWeight z := by
    filter_upwards [hb] with z h
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hz z))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (hz z)
  have h₃ : IntegrableOn (fun z => ‖a z‖ ^ 2 * stripWeight z) (stripRegion r) :=
    h₁.mono' ((ha.norm.pow 2).mul hi.aestronglyMeasurable) h₂
  have he : stripFlux a p =ᵐ[volume.restrict (stripRegion r)]
      fun z => -2 * (‖a z‖ ^ 2 * stripWeight z) := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi.prod measurableSet_Icc)] with z h
    rw [stripFlux, strip_trace (show 0 < (⟨z.1, z.2⟩ : ℂ).re from hr.trans h.1),
      stripWeight, div_eq_mul_inv]
    dsimp
    ring
  refine ⟨(Integrable.const_mul h₃ (-2)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul]
  refine ⟨rfl, ?_, mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (integral_nonneg (fun z => mul_nonneg (sq_nonneg _) (hz z)))⟩
  have hl := integral_mono_ae h₃ h₁ (h₂.mono (fun _ h => (le_abs_self _).trans h))
  rw [integral_const_mul, hw] at hl
  rw [div_eq_mul_inv]
  linarith

theorem strip_exact {r : ℝ} (hr : 0 < r) (b : ℂ) (p : ℝ × ℝ → PSL2) :
    (∫ z in stripRegion r, stripFlux (fun _ => b) p z) = -(2 * ‖b‖ ^ 2) / r := by
  rw [(strip_energy (a := fun _ => b) (C := ‖b‖) hr aestronglyMeasurable_const
      (Eventually.of_forall fun _ => le_rfl) p).2.1,
    integral_const_mul, (strip_integral hr).2, div_eq_mul_inv]
  ring

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
