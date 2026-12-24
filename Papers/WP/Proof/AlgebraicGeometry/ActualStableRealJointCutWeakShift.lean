import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakTangent

/-! The transgression on a moment level is unchanged by a tangential shear. -/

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


def shift (u : E →L[ℝ] ℝ) (τ : E) := ContinuousLinearMap.id ℝ E + u.smulRight τ

theorem shift_one (u : E →L[ℝ] ℝ) (τ : E) (η : Alt d 1)
    (h : η ![τ] = 0) : η.compContinuousLinearMap (shift u τ) = η := by
  let e := ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
  let β := e.symm η
  have he : η = e β := (e.apply_symm_apply η).symm
  have hb : β τ = 0 := by rw [he] at h; exact h
  rw [he]
  refine ContinuousAlternatingMap.ext fun v => ?_
  change β (v 0 + u (v 0) • τ) = β (v 0)
  rw [map_add, map_smul, hb, smul_zero, add_zero]

theorem shift_two (u ζ : E →L[ℝ] ℝ) (τ : E) (Q : Alt d 2)
    (hτ : ζ τ = 0) (h : ∀ v, ζ v = 0 → Q ![τ, v] = 0)
    (L : E →L[ℝ] E) (hL : ∀ v, ζ (L v) = 0) :
    (Q.compContinuousLinearMap (shift u τ)).compContinuousLinearMap L =
      Q.compContinuousLinearMap L := by
  apply bilinear_injective
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  let S := shift u τ
  change Q (S ∘ L ∘ ![x, y]) = Q (L ∘ ![x, y])
  rw [show L ∘ ![x, y] = ![L x, L y] by funext i; fin_cases i <;> rfl,
    show S ∘ ![L x, L y] = ![S (L x), S (L y)] by funext i; fin_cases i <;> rfl]
  change bilinear Q (L x + u (L x) • τ) (L y + u (L y) • τ) = _
  have hb : bilinear Q τ (L y) = 0 := h _ (hL _)
  have hc : bilinear Q (L x) τ = 0 := by
    change Q ![L x, τ] = 0
    rw [swap_pair, h _ (hL _), neg_zero]
  have hd : bilinear Q τ τ = 0 := h _ hτ
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hb, hc, hd,
    smul_zero, add_zero]
  rfl

theorem shift_transgress (u ζ : E →L[ℝ] ℝ) (τ : E) (Q A : Alt d 2)
    (η : Alt d 1) (hτ : ζ τ = 0) (hη : η ![τ] = 0)
    (hQ : ∀ v, ζ v = 0 → Q ![τ, v] = 0) (hA : ∀ v, ζ v = 0 → A ![τ, v] = 0)
    (L : E →L[ℝ] E) (hL : ∀ v, ζ (L v) = 0) (j : ℕ) :
    ((transgress Q A η j).compContinuousLinearMap (shift u τ)).compContinuousLinearMap L =
      (transgress Q A η j).compContinuousLinearMap L := by
  rw [← transgress_pullback, ← transgress_pullback, shift_two u ζ τ Q hτ hQ L hL,
    shift_two u ζ τ A hτ hA L hL, shift_one u τ η hη, transgress_pullback]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
