import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourTraceCaps
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralPositive

/-! The exact frame of a source cuff carries its deck word to positive translation. -/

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

theorem axis_pointwise (g' : PSL2) (h : ∀ t, g' • ax t = ax t) : g' = 1 := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g'
  have h₁ (t : ℝ) : A 1 0 ^ 2 * Real.exp t ^ 2 + A 1 1 ^ 2 = 1 := by
    have he := smul_axis_im A t
    rw [show A • ax t = ax t from h t, axis_im] at he
    have hm : Real.exp t / (A 1 0 ^ 2 * Real.exp t ^ 2 + A 1 1 ^ 2) =
        Real.exp t / 1 := he.symm.trans (div_one _).symm
    rw [div_eq_mul_inv, div_eq_mul_inv] at hm
    exact inv_injective (mul_left_cancel₀ (Real.exp_ne_zero _) hm)
  have h₀ := h₁ 0
  have h₂ := h₁ (Real.log 2)
  rw [Real.exp_zero] at h₀
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h₂
  have hc : A 1 0 = 0 := by nlinarith only [h₀, h₂]
  have hd : A 1 1 ^ 2 = 1 := by simpa [hc] using h₀
  have hn : A 1 1 ≠ 0 := by intro hn; rw [hn] at hd; norm_num at hd
  have hb := smul_axis_re_div_im A 0
  rw [show A • ax 0 = ax 0 from h 0, axis_re] at hb
  have hz : A 0 1 = 0 := (mul_eq_zero.mp (by simpa [hc] using hb.symm :
    A 0 1 * A 1 1 = 0)).resolve_right hn
  have he : A 0 0 * A 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using A.property
  have ha : A 0 0 = A 1 1 := mul_right_cancel₀ hn (he.trans ((sq _).symm.trans hd).symm)
  rcases sq_eq_one_iff.mp hd with h | h
  · have hi : A = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, h, hc, hz]
    rw [hi, QuotientGroup.mk_one]
  have hi : A = -(1 : SL₂) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, h, hc, hz]
  rw [hi, projective_class_neg_eq, QuotientGroup.mk_one]

theorem shore_frame :
    (proj D₁.normalization)⁻¹ * (w.deck : PSL2) * proj D₁.normalization =
      proj (dT w.period) := by
  apply inv_mul_eq_one.mp
  apply axis_pointwise
  intro t
  rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, eq_inv_smul_iff]
  symm
  change (w.deck : PSL2) • (D₁.normalization • ax t) =
    D₁.normalization • (dT w.period • ax t)
  rw [diagonal_axis, ← D₁.normalizedAxis, ← D₁.normalizedAxis, w.translates]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
