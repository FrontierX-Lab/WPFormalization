import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeFinite

/-! Comparison of regular sections with analytic functions on a smooth compact curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation


theorem expand_pole {z : ℂ} {u : ℂ → ℂ} (m : ℕ) (hu : AnalyticAt ℂ u z) :
    ∃ (p : Polynomial ℂ) (a : ℂ → ℂ), AnalyticAt ℂ a z ∧
      ∀ w ≠ z, u w * (w - z)⁻¹ ^ m = a w + p.eval (w - z)⁻¹ := by
  induction m generalizing u with
  | zero => exact ⟨0,u,hu,by simp⟩
  | succ m ih =>
    obtain ⟨s,hs⟩ := hu
    obtain ⟨p,a,ha,h⟩ := ih (u := dslope u z)
      ⟨s.fslope,hs.has_fpower_series_dslope_fslope⟩
    refine ⟨p + Polynomial.C (u z) * Polynomial.X ^ (m + 1),a,ha,fun w hw => ?_⟩
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X,← add_assoc,← h w hw]
    have he : (w - z) * dslope u z w = u w - u z := sub_smul_dslope u z w
    conv_lhs => rw [show u w = (w - z) * dslope u z w + u z by rw [he,sub_add_cancel]]
    rw [add_mul,pow_succ]
    have h₀ := sub_ne_zero.mpr hw
    field_simp

theorem principal {z : ℂ} {u : ℂ → ℂ} (hu : MeromorphicAt u z) :
    ∃ (p : Polynomial ℂ) (a : ℂ → ℂ), AnalyticAt ℂ a z ∧
      ∀ w ≠ z, u w = a w + p.eval (w - z)⁻¹ := by
  obtain ⟨m,hm⟩ := hu
  obtain ⟨p,a,ha,h⟩ := expand_pole m hm
  refine ⟨p,a,ha,fun w hw => ?_⟩
  rw [← h w hw,smul_eq_mul,inv_pow]
  have h₀ := sub_ne_zero.mpr hw
  field_simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
