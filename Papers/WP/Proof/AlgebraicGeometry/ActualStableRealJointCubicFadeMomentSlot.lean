import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendContraction

/-! Contract a stationary flux with an arbitrary one-form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d : ℕ}
local notation "E" => RealModel d


def capSlot (T : Alt d 2) (τ : E) : E →L[ℝ] ℝ := (bilinear T τ).toContinuousLinearMap

theorem cap_slot_apply (T : Alt d 2) (τ v : E) : capSlot T τ v = T ![τ, v] := rfl

theorem cap_stationary (Q : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ)
    (τ : E) (hQ : ∀ v, Q ![τ, v] = -ξ v) :
    flux Q 0 β ξ = β ![τ] * liouville Q := by
  have hξ : ξ τ = 0 := by
    have he := swap_pair Q τ τ
    rw [hQ] at he
    linarith
  by_cases hn : τ = 0
  · have hz : ξ = 0 := by
      ext v
      have he : Q ![τ, v] = 0 := Q.toAlternatingMap.map_coord_zero 0 hn
      exact neg_eq_zero.mp ((hQ v).symm.trans he)
    have hb : β ![τ] = 0 := β.toAlternatingMap.map_coord_zero 0 hn
    rw [hz, flux_zero, hb, zero_mul]
  obtain ⟨i,hi⟩ : ∃ i, τ i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let q : E →L[ℝ] ℝ := (τ i)⁻¹ • ContinuousLinearMap.proj i
  let θ := ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) q
  have hθ : θ ![τ] = 1 := by
    change (τ i)⁻¹ * τ i = 1
    exact inv_mul_cancel₀ hi
  have hh : ∀ v, ξ v = 0 → Q ![τ, v] = 0 := by
    intro v hv
    rw [hQ, hv, neg_zero]
  rw [flux_angular _ _ _ θ _ τ hθ hξ hh (by simpa using hh),
    stationary_contraction _ _ _ hθ hQ]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
