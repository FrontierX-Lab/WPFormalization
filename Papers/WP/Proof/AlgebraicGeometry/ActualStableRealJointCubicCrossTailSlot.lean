import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossCoeff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistWedge

/-! The WP error stays small after adding any uniformly bounded two-form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree Annuli Boundary
variable {d : ℕ}
local notation "E" => RealModel d

theorem tail_slot_bound {H : E → ℝ} {Q P : Alt d 2} {Y : E} {ξ : E →L[ℝ] ℝ}
    {m R D F : ℝ} (hm : 0 < m) (hP : ‖P‖ ≤ R)
    (hu : ∀ v, ‖v‖ ^ 2 ≤ H v) (hy : ‖Y‖ ≤ D * m ^ 3)
    (hz : ∀ v, ((ξ + capSlot Q Y) v) ^ 2 ≤ F * m ^ 6 * H v) (v : E) :
    ((ξ + capSlot (Q + P) Y) v) ^ 2 ≤ (2 * (F + (R * D) ^ 2)) * m ^ 6 * H v := by
  have hR := (norm_nonneg _).trans hP
  have he := P.le_opNorm ![Y,v]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  have hv : ‖P ![Y,v]‖ ≤ R * D * m ^ 3 * ‖v‖ := by
    refine he.trans ?_
    rw [mul_assoc _ _ ‖v‖,mul_assoc R,← mul_assoc D]
    exact mul_le_mul hP (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
      (by positivity) hR
  have ha : P ![Y,v] ^ 2 ≤ (R * D) ^ 2 * m ^ 6 * H v := by
    rw [← sq_abs,← Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
    rw [mul_pow,mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (hu v) (by positivity)
  have h : (ξ + capSlot (Q + P) Y) v = (ξ + capSlot Q Y) v + P ![Y,v] := by
    rw [add_apply,add_apply,cap_slot_apply,
      cap_slot_apply,ContinuousAlternatingMap.add_apply,add_assoc]
  rw [h]
  linarith only [hz v,ha,sq_nonneg ((ξ + capSlot Q Y) v - P ![Y,v])]

set_option maxHeartbeats 800000 in
-- The common mass bound controls both the endpoint volume difference and the mixed wedge.
theorem tail_stationary_bound {H : E → ℝ} {Q P : Alt d 2} {Y : E} {ξ : E →L[ℝ] ℝ}
    {β : Alt d 1} {m R D F B C W w b : ℝ} (hm : 0 < m) (hP : ‖P‖ ≤ R)
    (hu : ∀ v, ‖v‖ ^ 2 ≤ H v) (hy : ‖Y‖ ≤ D * m ^ 3)
    (hz : ∀ v, ((ξ + capSlot Q Y) v) ^ 2 ≤ F * m ^ 6 * H v)
    (hβ : ∀ v, (m * ‖β ![v]‖) ^ 2 ≤ B * H v)
    (he : ‖β ![Y]‖ ≤ C * m ^ 2) (hw : ‖w‖ ≤ W)
    (hq : Controlled H 1 Q) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hh : let A := 1 + R + (2 * (F + (R * D) ^ 2) + B)
          ∀ U V T, Controlled H A U → Controlled H A V → Controlled H A T →
            ‖localizedMass U V T‖ ≤ b) :
    ‖w * flux (Q + P) 0 β ξ‖ ≤ m ^ 2 *
      (C * (W * b + ‖w * liouville Q‖) + W * b) := by
  have hR := (norm_nonneg _).trans hP
  have hn : ∀ v, 0 ≤ H v := fun v => (sq_nonneg _).trans (hu v)
  have hp := Controlled.bounded hu hP
  have hb := hh Q P P (hq.mono hn (by linarith [sq_nonneg (R * D)]))
    (hp.mono hn (by linarith [sq_nonneg (R * D)])) (hp.mono hn (by linarith [sq_nonneg (R * D)]))
  have ht := waist_mixed_wedge hm hβ (tail_slot_bound hm hP hu hy hz) (a := 1)
    ⟨zero_le_one,le_rfl⟩
  rw [one_smul] at ht
  have ht' := hh (Q + P) 0 _
    ((hq.add hp).mono hn (by linarith [sq_nonneg (R * D)]))
    (Controlled.bounded hu (by rw [norm_zero]; positivity)) (ht.mono hn (by linarith))
  rw [localized_flux,flux_smul,norm_mul,Real.norm_of_nonneg
    (by positivity : 0 ≤ (m ^ 2)⁻¹),inv_mul_le_iff₀ (by positivity)] at ht'
  rw [radial_endpoint] at hb
  have hvol : ‖w * liouville (Q + P)‖ ≤ W * b + ‖w * liouville Q‖ := by
    refine (norm_le_norm_sub_add _ (w * liouville Q)).trans (add_le_add_left ?_ _)
    rw [← mul_sub,norm_mul]
    exact mul_le_mul hw hb (norm_nonneg _) ((norm_nonneg _).trans hw)
  have hc := order_contraction (Q + P) 0 β ξ Y 0
  simp only [Nat.cast_zero,zero_add,one_mul,zero_mul,add_zero,bendCoeff_zero,
    orderVolume_zero] at hc
  rw [hc,mul_add,mul_left_comm w,mul_add (m ^ 2)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,mul_left_comm (m ^ 2) C,← mul_assoc]
    exact mul_le_mul he hvol (norm_nonneg _) ((norm_nonneg _).trans he)
  rw [norm_mul,mul_left_comm (m ^ 2) W]
  exact mul_le_mul hw ht' (norm_nonneg _) ((norm_nonneg _).trans hw)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
