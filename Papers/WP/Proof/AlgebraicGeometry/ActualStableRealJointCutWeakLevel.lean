import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakShift

/-! A singular shear kills the normal flux from a tangential differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


theorem shift_wedge (u ζ : E →L[ℝ] ℝ) (τ : E) (hτ : ζ τ = 0) (F : Alt d k) :
    (realModelOneWedge ζ F).compContinuousLinearMap (shift u τ) =
      realModelOneWedge ζ (F.compContinuousLinearMap (shift u τ)) := by
  let S := shift u τ
  have hS (x : E) : ζ (S x) = ζ x := by
    change ζ (x + u x • τ) = _
    rw [map_add, map_smul, hτ, smul_zero, add_zero]
  refine ContinuousAlternatingMap.ext fun v => ?_
  change realModelOneWedge ζ F (S ∘ v) = _
  rw [realModelOneWedge_apply, realModelOneWedge_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, hS]
  rfl

theorem to_kernel (ζ : E →L[ℝ] ℝ) :
    ∃ L : E →L[ℝ] E, (∀ x, ζ (L x) = 0) ∧ ∀ x, ζ x = 0 → L x = x := by
  by_cases h : ∀ x, ζ x = 0
  · exact ⟨ContinuousLinearMap.id ℝ E, h, fun _ _ => rfl⟩
  push Not at h
  obtain ⟨x, hx⟩ := h
  refine ⟨shift ζ (-(ζ x)⁻¹ • x), fun y => ?_, fun y hy => ?_⟩
  · change ζ (y + ζ y • (-(ζ x)⁻¹ • x)) = 0
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hx]
    ring
  change y + ζ y • (-(ζ x)⁻¹ • x) = _
  rw [hy, zero_smul, add_zero]

theorem shift_invariant (u ζ : E →L[ℝ] ℝ) (τ : E) (Q A : Alt d 2)
    (η : Alt d 1) (hτ : ζ τ = 0) (hη : η ![τ] = 0)
    (hQ : ∀ v, ζ v = 0 → Q ![τ, v] = 0) (hA : ∀ v, ζ v = 0 → A ![τ, v] = 0)
    (j : ℕ) :
    (realModelOneWedge ζ (transgress Q A η j)).compContinuousLinearMap (shift u τ) =
      realModelOneWedge ζ (transgress Q A η j) := by
  rw [shift_wedge u ζ τ hτ]
  apply wedge_congr
  intro v hv
  obtain ⟨L, hL, hl⟩ := to_kernel ζ
  have he : L ∘ v = v := funext fun i => hl _ (hv i)
  have e := shift_transgress u ζ τ Q A η hτ hη hQ hA L hL j
  let F := transgress Q A η j
  have hj : F.compContinuousLinearMap (shift u τ) (L ∘ v) = F (L ∘ v) :=
    congrArg (fun a : Alt d (2 * j + 1) => a v) e
  rwa [he] at hj

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
