import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRegularBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLimit

/-! Uniform estimates imply pointwise domination by the limiting physical density. -/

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

namespace Gauge

variable {hr} (G : Gauge hr)

theorem relative_bound {d : ℕ} (α β : Alt d 2) (A : RealModel d →L[ℝ] RealModel d)
    (h : |A.det| * liouville α = 1) {C : ℝ} (hc : ‖liouville (β.compContinuousLinearMap A)‖ ≤ C) :
    ‖liouville β‖ ≤ C * liouville α := by
  have hn : 0 < |A.det| := lt_of_le_of_ne (abs_nonneg _) (by
    intro he
    rw [← he,zero_mul] at h
    exact zero_ne_one h)
  rw [liouville_pullback,norm_mul,Real.norm_eq_abs] at hc
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_left_comm,h,mul_one]
  exact hc

/-- Bounds are in a frame of unit volume for the proposed limiting form.
The derivative of the height and the primitive need only have bounded product. -/
def Controlled (L : Fin n → ℝ) (u : Cutoff (domains hr)) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ smoothPart hr u, ∃ A : V →L[ℝ] V,
    |A.det| * liouville (G.limit L u.target x) = 1 ∧
    ‖((smoothSlice hr L).val.val u.target x).compContinuousLinearMap A‖ ≤ B ∧
    ‖(extDeriv (G.form u.target) x).compContinuousLinearMap A‖ ≤ B ∧
    ‖(fderiv ℝ (G.height u.target) x).comp A‖ *
      ‖(G.form u.target x).compContinuousLinearMap A‖ ≤ B

theorem bound (L : Fin n → ℝ) (u : Cutoff (domains hr)) (h : G.Controlled L u) :
    ∃ M : ℝ, ∀ j : ℕ, ∀ x ∈ smoothPart hr u,
      ‖liouville ((regular hr L (G.truncate j)).val.val u.target x)‖ ≤
        M * liouville (G.limit L u.target x) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,hc⟩ := transition_bound
  obtain ⟨M,_,hm⟩ := liouville_bound d₀
    (show 0 ≤ B + (2 * (C * B) + B) by positivity)
  refine ⟨M,?_⟩
  intro j x hx
  obtain ⟨A,hA,h₁,h₂,h₃⟩ := h x hx
  exact relative_bound _ _ A hA (hm _ (G.regular_bound hC hc L j u.target hx.2 A h₁ h₂ h₃))

end Gauge

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
