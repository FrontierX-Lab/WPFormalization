import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleWeight

/-! A hyperbolic local symbol recovers the Levi form and tests its positive directions. -/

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

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville

variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    (S : Relative.Symbol (weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


def traceIntegral (φ : S.Index → Model d₀ × ℂ → ℝ) (u v : V) : ℝ :=
  letI := S.finite
  integrated S.cover φ (c₀ u) (c₀ v)

theorem levi_trace (hx : x ∈ smoothOpen hr i)
    (h : letI := S.finite
         Hyperbolic S.curvature φ) (u v : V) :
    N.levi i x u v = traceIntegral S φ u v := by
  let _ := S.finite
  rw [← weight_hessian N i hx, S.projection _ _ (weight_smooth N i hx)]
  exact (Hyperbolic.integrate h _ _ (S.integrable _ _)).symm

def detected (φ : S.Index → Model d₀ × ℂ → ℝ) : Prop :=
  letI := S.finite
  (∀ k z, 0 ≤ S.cover.weight k k (c₀ x, z)) ∧ ∀ u : V, u ≠ 0 →
    ∃ k z, 0 < S.cover.weight k k (c₀ x, z) ∧ tangent J₀ (φ k) (c₀ u) (c₀ x, z) ≠ 0

theorem levi_positive (hx : x ∈ smoothOpen hr i)
    (h : letI := S.finite
         Hyperbolic S.curvature φ) (hd : detected S φ) : N.Positive i x := by
  let _ := S.finite
  intro v hv
  rw [levi_trace S hx h,traceIntegral,complex_rotation]
  exact positive h Relative.complex_square hd.1 (c₀ v) (S.integrable _ _) (hd.2 v hv)

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
