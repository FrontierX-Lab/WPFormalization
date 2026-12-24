import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanBoundedCurrent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLeviCoefficient

/-! The vanishing case of the one-dimensional Levi energy estimate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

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
local notation "SL₂" => SL(2, ℝ)
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}


open Pieces.Moving SmoothCurves Boundary ContinuousAlternatingMap
open scoped Real

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)
local notation "e₀" => horizontal (WP.dimension g n)
local notation "r₀" => SmoothCurves.rotation (WP.dimension g n) (horizontal (WP.dimension g n))
local notation "Slots" => Fin (2 * WP.dimension g n)

variable {N : Scalar hr 0} {i : Index (families hr)}

theorem weak_dichotomy (hd : d₀ = 1) (hx : x ∈ smoothOpen hr i)
    (hp : 0 ≤ leviCoefficient (N.value i) x) :
    N.Positive i x ∨ ∀ u v : V, N.levi i x u v = 0 := by
  let B := leviDual N i hx
  have hs (v w : V) : B v w = -B w v := by
    change N.levi i x v w = -N.levi i x w v
    unfold Scalar.levi
    ring
  have hB : B e₀ r₀ = leviCoefficient (N.value i) x := levi_coefficient hx
  rcases lt_or_eq_of_le hp with h | h
  · exact Or.inl (line_skew_positive hd B hs (h.trans_eq hB.symm))
  right
  intro v w
  exact line_skew_unique hd B (fun _ => 0) hs (fun _ _ => by simp) (hB.trans h.symm) v w

theorem weak_trace_sign (hd : d₀ = 1) (hx : x ∈ smoothOpen hr i)
    (hp : 0 ≤ leviCoefficient (N.value i) x) (u : V) :
    dir u (dir u (N.value i)) x + dir (J₀ u) (dir (J₀ u) (N.value i)) x ≤ 0 := by
  rcases weak_dichotomy hd hx hp with h | h
  · exact trace_sign hx h u
  have hu := (h u (J₀ u)).ge
  rw [trace_formula hx] at hu
  exact nonpos_of_mul_nonneg_right hu (neg_lt_zero.mpr (by positivity))

theorem weak_energy_norm (hd : d₀ = 1) (hx : x ∈ smoothOpen hr i)
    (hp : 0 ≤ leviCoefficient (N.value i) x)
    {T : ℝ} (ht : 0 ≤ T) (h : ∀ k : Slots,
      burden (N.value i) (unitVector k) (J₀ (unitVector k)) x ≤ T) :
    ‖N.metrics.curvature 0 i x‖ ≤ (2 * d₀ : ℕ) * ((2 * d₀ : ℕ) * (4 * π)⁻¹) * T ∧
    ‖(N.metrics.connections.potential 0).form i x‖ ^ 2 ≤
      ((2 * d₀ : ℕ) * (4 * π)⁻¹) ^ 2 * T := by
  rcases weak_dichotomy hd hx hp with h' | h'
  · exact energy_norm hx h' ht h
  constructor
  · have hz : N.metrics.curvature 0 i x = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      rw [show v = ![v 0, v 1] by funext j; fin_cases j <;> rfl, N.curvature_apply i hx]
      exact h' _ _
    rw [hz, norm_zero]
    positivity
  rw [← Real.sq_sqrt ht, ← mul_pow, mul_assoc, N.connection_eq i hx]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Fin.prod_univ_one, dc_apply]
  refine coordinate_bound (slopeMap (ContinuousLinearMap.id ℝ V) N i x)
    (B := (4 * π)⁻¹ * Real.sqrt T) ?_ (v 0)
  intro k
  change ‖(4 * π)⁻¹ * dir (J₀ (unitVector k)) (N.value i) x‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ (4 * π)⁻¹ by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt ht, Real.norm_eq_abs, sq_abs]
  have hb := h k
  unfold burden at hb
  linarith only [hb, weak_trace_sign hd hx hp (unitVector k),
    sq_nonneg (dir (unitVector k) (N.value i) x)]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
