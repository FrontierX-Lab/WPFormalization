import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreFrame

/-! A cuff period strictly separates the diagonal entries of either parabolic factor. -/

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

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped MatrixGroups UpperHalfPlane Pointwise
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP.TraceCoordinates

local notation "SL₂" => SL(2, ℝ)
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))
local notation "dT" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "ax" => WP.Geometry.HyperbolicModel.Axial.axis

variable {Γ : SurfaceGroup} {w : PSLAxis Γ} (D₁ : CutSides w)

theorem parabolic_factor_entry {t : ℝ} (ht : 0 < t) (A : SL₂) (hA : tr A = 2)
    (hp : IsParabolicPSL ((proj A)⁻¹ * proj (dT t))) : 1 < A 0 0 := by
  have hh : |tr(A⁻¹ * dT t)| = 2 := by
    apply parabolic_abs_trace
    change IsParabolicPSL (proj (A⁻¹ * dT t))
    rwa [map_mul, map_inv]
  have he : tr(A⁻¹ * dT t) =
      A 1 1 * Real.exp (t / 2) + A 0 0 * (Real.exp (t / 2))⁻¹ := by
    change Matrix.trace (Matrix.adjugate A.val * (dT t).val) = _
    simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, diagonal_val]
  let p := Real.exp (t / 2)
  have hp₀ : 0 < p := Real.exp_pos _
  have h₁ : 1 < p := Real.one_lt_exp_iff.mpr (by positivity)
  have h₂ : p⁻¹ < p := (inv_lt_one_of_one_lt₀ h₁).trans h₁
  have h₃ : 2 < p + p⁻¹ := by
    apply (mul_lt_mul_iff_left₀ hp₀).mp
    rw [add_mul, inv_mul_cancel₀ hp₀.ne']
    nlinarith only [sq_pos_of_pos (sub_pos.mpr h₁)]
  have h₄ : A 1 1 * p + A 0 0 * p⁻¹ ≤ 2 := he ▸ (le_abs_self _).trans_eq hh
  rw [Matrix.trace_fin_two] at hA
  by_contra! hn
  have h₅ := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h₂.le)
  linarith only [h₄, h₃, h₅, congrArg (fun r => r * p) hA]

theorem parabolic_column (B : SL₂) (s : ℝ) :
    let A := B * unipotent s * B⁻¹
    tr A = 2 ∧ A 0 0 = 1 - s * B 0 0 * B 1 0 ∧ A 1 0 = -s * B 1 0 ^ 2 := by
  have he := B.property
  rw [Matrix.det_fin_two] at he
  let M := B.val * (unipotent s).val * Matrix.adjugate B.val
  change Matrix.trace M = 2 ∧ M 0 0 = _ ∧ M 1 0 = _
  simp [M, Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, unipotent,
    Fin.sum_univ_two]
  constructor
  · linear_combination 2 * he
  constructor
  · linear_combination he
  ring

theorem side_limit (a b : ℝ)
    (h : ∀ t, a * Real.exp t + b / Real.exp t ≤ 0) : a ≤ 0 := by
  by_contra! ha
  let p := 1 + |b| / a
  have hp : 1 ≤ p := le_add_of_nonneg_right (by positivity)
  have h₀ := zero_lt_one.trans_le hp
  have ht := h (Real.log p)
  rw [Real.exp_log h₀] at ht
  have h₁ : -|b| ≤ b / p := by
    apply (le_div_iff₀ h₀).mpr
    have hs := mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr (abs_nonneg b))
    rw [mul_one] at hs
    exact hs.trans (neg_abs_le b)
  have h₂ : a * p = a + |b| := by
    dsimp only [p]
    rw [mul_add, mul_one, mul_div_cancel₀ _ ha.ne']
  linarith only [ha, ht, h₁, h₂]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
