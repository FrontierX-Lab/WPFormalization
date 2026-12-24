import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteDilation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneContourCosts

/-! Positive dilation of the literal two-sided Brownian plane code. The
exterior half-lines in the lifetime relation transform together with the
two endpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

private theorem mulRight_image_uIcc (T : ℝ) (hT : 0 < T) (s t : ℝ) :
    (fun u => u * T) '' uIcc s t = uIcc (s * T) (t * T) := by
  let e := OrderIso.mulRight₀ T hT
  change e '' uIcc s t = _
  rw [uIcc, e.image_Icc, e.map_inf, e.map_sup]
  rfl

theorem lifetimeInterval_image_dilation (T : ℝ) (hT : 0 < T) (s t : ℝ) :
    (fun u => u * T) '' planeLifetimeInterval s t = planeLifetimeInterval (s * T) (t * T) := by
  have hSign : 0 ≤ (s * T) * (t * T) ↔ 0 ≤ s * t := by
    rw [show s * T * (t * T) = (s * t) * (T * T) by ring]
    exact mul_nonneg_iff_of_pos_right (mul_pos hT hT)
  by_cases h : 0 ≤ s * t
  · rw [planeLifetimeInterval, ite_eq_left h, planeLifetimeInterval, ite_eq_left (hSign.mpr h)]
    exact mulRight_image_uIcc T hT s t
  · rw [planeLifetimeInterval, ite_eq_right h, planeLifetimeInterval, ite_eq_right (mt hSign.mp h),
      image_union]
    let e := OrderIso.mulRight₀ T hT
    change e '' Iic (min s t) ∪ e '' Ici (max s t) = _
    rw [e.image_Iic, e.image_Ici, e.map_inf, e.map_sup]
    rfl

/-- The original nonnegative lifetime path at its new time and height units. -/
def dilatedLifetime (T a : ℝ) (ha : 0 ≤ a) (X : NonnegativeLifetimePath) :
    NonnegativeLifetimePath :=
  ⟨⟨dilatedPath T a X.val, continuous_dilatedPath T a X.val X.val.continuous⟩,
    fun t => mul_nonneg ha (X.property (t/T))⟩

theorem planeTreeSame_dilation (T a : ℝ) (hT : 0 < T) (ha : 0 < a)
    (X : NonnegativeLifetimePath) (s t : ℝ) :
    planeTreeSame (dilatedLifetime T a ha.le X).val (s * T) (t * T) ↔
      planeTreeSame X.val s t := by
  have hLift (u : ℝ) : (dilatedLifetime T a ha.le X).val (u * T) = a * X.val u := by
    change a * X.val ((u * T) / T) = _
    rw [mul_div_cancel_right₀ _ hT.ne']
  rw [planeTreeSame_iff_lowerBound, planeTreeSame_iff_lowerBound, hLift, hLift,
    ← lifetimeInterval_image_dilation T hT s t]
  simp only [mul_right_inj' ha.ne', forall_mem_image, hLift, mul_le_mul_iff_right₀ ha]

private theorem innerInf_dilation (T a : ℝ) (hT : 0 < T) (ha : 0 < a)
    (z : C(ℝ,ℝ)) (s t : ℝ) :
    sInf (dilatedPath T a z '' uIcc (s * T) (t * T)) = a * sInf (z '' uIcc s t) := by
  rw [← mulRight_image_uIcc T hT, image_image]
  have he : dilatedPath T a z ∘ (fun u => u * T) = (fun y => a * y) ∘ z := by
    funext u
    simp only [Function.comp_apply, dilatedPath, mul_div_cancel_right₀ _ hT.ne']
  change sInf ((dilatedPath T a z ∘ (fun u => u * T)) '' uIcc s t) = _
  rw [he]
  change sInf ((fun y : ℝ => a * z y) '' uIcc s t) = _
  rw [← image_image (fun y : ℝ => a * y) z (uIcc s t)]
  let S := z '' uIcc s t
  change sInf ((fun y => a * y) '' S) = a * sInf S
  have hS : S.Nonempty := (show (uIcc s t).Nonempty from ⟨s,left_mem_uIcc⟩).image _
  have hb : BddBelow S := (isCompact_uIcc.image z.continuous).bddBelow
  have hb' : BddBelow ((fun y => a * y) '' S) := ⟨a * sInf S, by
    rintro _ ⟨u,hu,rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hb hu) ha.le⟩
  apply le_antisymm
  · rw [mul_comm a]
    apply (div_le_iff₀ ha).mp
    apply le_csInf hS
    intro u hu
    exact (div_le_iff₀ ha).mpr ((csInf_le hb' ⟨u,hu,rfl⟩).trans_eq (mul_comm a u))
  · apply le_csInf (hS.image _)
    rintro _ ⟨u,hu,rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hb hu) ha.le

theorem intervalLabelCost_dilation (T a : ℝ) (hT : 0 < T) (ha : 0 < a)
    (z : C(ℝ,ℝ)) (s t : ℝ) :
    intervalLabelCost (dilatedPath T a z) (s * T) (t * T) = a * intervalLabelCost z s t := by
  change a * z ((s * T) / T) + a * z ((t * T) / T) -
      2 * sInf (dilatedPath T a z '' uIcc (s * T) (t * T)) =
      a * (z s + z t - 2 * sInf (z '' uIcc s t))
  rw [innerInf_dilation T a hT ha z, mul_div_cancel_right₀ _ hT.ne',
    mul_div_cancel_right₀ _ hT.ne']
  ring

/-- All original two-sided quotient distances scale by the label multiplier
under the actual time and lifetime dilation. -/
theorem planeCodeProjection_dist_dilation (T a h : ℝ) (hT : 0 < T) (ha : 0 < a) (hh : 0 < h)
    (X : NonnegativeLifetimePath) (z : C(ℝ,ℝ)) (s t : ℝ) :
    dist (planeCodeProjection (dilatedLifetime T h hh.le X).val (dilatedPath T a z) (s * T))
      (planeCodeProjection (dilatedLifetime T h hh.le X).val (dilatedPath T a z) (t * T)) =
      a * dist (planeCodeProjection X.val z s) (planeCodeProjection X.val z t) := by
  let time := (OrderIso.mulRight₀ T hT).toEquiv
  have hc := chainEDistance_dilation (planeTreeSame X.val)
    (planeTreeSame (dilatedLifetime T h hh.le X).val) (planeCost z)
    (planeCost (dilatedPath T a z)) time (ENNReal.ofReal a)
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top
    (planeTreeSame_dilation T h hT hh X) (fun u v => by
      change ENNReal.ofReal (intervalLabelCost (dilatedPath T a z) (u * T) (v * T)) = _
      rw [intervalLabelCost_dilation T a hT ha z, ENNReal.ofReal_mul ha.le]
      rfl) s t
  change (chainEDistance _ _ (time s) (time t)).toReal = a * (chainEDistance _ _ _ _).toReal
  rw [hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]

end WP.V5.Brownian.TangentCoding
