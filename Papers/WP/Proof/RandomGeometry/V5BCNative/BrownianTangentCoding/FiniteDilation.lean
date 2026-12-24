import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ChainDilation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes

/-! Dilation of the actual finite contour formula. Rescaling excursion
duration by Λ⁴, lifetime height by Λ², and labels by Λ preserves every
tree identification and scales exactly the quotient distances by Λ. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

open Set

def dilatedPath (T a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := a*f (t/T)

theorem continuous_dilatedPath (T a : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (dilatedPath T a f) :=
  continuous_const.mul (hf.comp (continuous_id.div_const T))

def scaleFiniteTime (T : ℝ) (hT : 0<T) : Icc (0:ℝ) 1 ≃ Icc 0 T where
  toFun s := ⟨s.val*T,mul_nonneg s.property.1 hT.le,
    (mul_le_mul_of_nonneg_right s.property.2 hT.le).trans_eq (one_mul _)⟩
  invFun t := ⟨t.val/T,div_nonneg t.property.1 hT.le,
    (div_le_iff₀ hT).mpr (t.property.2.trans_eq (one_mul _).symm)⟩
  left_inv s := Subtype.ext (mul_div_cancel_right₀ s.val hT.ne')
  right_inv t := Subtype.ext (div_mul_cancel₀ t.val hT.ne')

private theorem scaled_min (T : ℝ) (hT : 0<T) (s t : ℝ) :
    min s t*T = min (s*T) (t*T) :=
  (OrderIso.mulRight₀ T hT).map_inf s t

private theorem scaled_max (T : ℝ) (hT : 0<T) (s t : ℝ) :
    max s t*T = max (s*T) (t*T) :=
  (OrderIso.mulRight₀ T hT).map_sup s t

private theorem scaled_innerArc (T : ℝ) (hT : 0<T) (s t : ℝ) :
    (fun u => u*T) '' uIcc s t = uIcc (s*T) (t*T) := by
  change (fun u => u*T) '' Icc (min s t) (max s t) = Icc (min (s*T) (t*T)) (max (s*T) (t*T))
  rw [← scaled_min T hT,← scaled_max T hT]
  exact (OrderIso.mulRight₀ T hT).image_Icc _ _

private theorem scaled_outerArc (T : ℝ) (hT : 0<T) (s t : ℝ) :
    (fun u => u*T) '' (Icc 0 (min s t) ∪ Icc (max s t) 1) =
      Icc 0 (min (s*T) (t*T)) ∪ Icc (max (s*T) (t*T)) T := by
  rw [image_union,← scaled_min T hT,← scaled_max T hT]
  simpa only [OrderIso.mulRight₀_apply,zero_mul,one_mul] using
    congrArg₂ (· ∪ ·) ((OrderIso.mulRight₀ T hT).image_Icc 0 (min s t))
      ((OrderIso.mulRight₀ T hT).image_Icc (max s t) 1)

private theorem scaled_image_inf (T a : ℝ) (hT : 0<T) (ha : 0<a)
    (f : ℝ → ℝ) (hf : Continuous f) {K : Set ℝ} (hK : IsCompact K) (hK₀ : K.Nonempty) :
    sInf (dilatedPath T a f '' ((fun u => u*T) '' K)) = a*sInf (f '' K) := by
  have he : dilatedPath T a f '' ((fun u => u*T) '' K) = (fun x => a*x) '' (f '' K) := by
    rw [image_image,image_image]
    congr 1
    funext t
    simp only [dilatedPath,mul_div_cancel_right₀ _ hT.ne']
  rw [he]
  have hBdd : BddBelow (f '' K) := (hK.image hf).bddBelow
  have hBddScaled : BddBelow ((fun x => a*x) '' (f '' K)) := by
    refine ⟨a*sInf (f '' K),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hBdd hx) ha.le
  apply le_antisymm
  · rw [mul_comm a (sInf (f '' K))]
    apply (div_le_iff₀ ha).mp
    apply le_csInf (hK₀.image _)
    intro x hx
    exact (div_le_iff₀ ha).mpr ((csInf_le hBddScaled ⟨x,hx,rfl⟩).trans_eq (mul_comm a x))
  · apply le_csInf ((hK₀.image _).image _)
    rintro _ ⟨x,hx,rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hBdd hx) ha.le

/-- Positive lifetime and time dilation preserve the covariance minimum,
with exactly the same factor as the lifetime amplitude. -/
theorem finiteLifetimeCovariance_dilation (T a : ℝ) (hT : 0 < T) (ha : 0 < a)
    (e : C(ℝ, ℝ)) (s t : Icc (0 : ℝ) 1) :
    finiteLifetimeCovariance (dilatedPath T a e) (scaleFiniteTime T hT s) (scaleFiniteTime T hT t) =
      a * finiteLifetimeCovariance e s t := by
  change sInf (dilatedPath T a e '' uIcc ((s : ℝ) * T) ((t : ℝ) * T)) =
    a * sInf (e '' uIcc (s : ℝ) (t : ℝ))
  rw [← scaled_innerArc T hT]
  exact scaled_image_inf T a hT ha e e.continuous isCompact_uIcc nonempty_uIcc

/-- The actual finite tree equivalence is unchanged by positive lifetime
scaling and positive time dilation. -/
theorem finiteTreeSame_dilation (T a : ℝ) (hT : 0<T) (ha : 0<a) (e : ℝ → ℝ)
    (he : Continuous e) (s t : Icc (0:ℝ) 1) :
    finiteTreeSame T (dilatedPath T a e) (scaleFiniteTime T hT s) (scaleFiniteTime T hT t) ↔
      finiteTreeSame 1 e s t := by
  unfold finiteTreeSame finiteLifetimeCovariance
  change (a*e (((s:ℝ)*T)/T) + a*e (((t:ℝ)*T)/T) -
    2*sInf (dilatedPath T a e '' uIcc ((s:ℝ)*T) ((t:ℝ)*T)) = 0) ↔ _
  rw [←scaled_innerArc T hT,scaled_image_inf T a hT ha e he isCompact_uIcc ⟨s,left_mem_uIcc⟩,
    mul_div_cancel_right₀ _ hT.ne',mul_div_cancel_right₀ _ hT.ne']
  rw [show a*e s + a*e t - 2*(a*sInf (e '' uIcc (s:ℝ) t)) =
    a*(e s + e t - 2*sInf (e '' uIcc (s:ℝ) t)) by ring,mul_eq_zero]
  simp only [ha.ne',false_or]
  rfl

/-- The exact cyclic label cost changes by the label scale. -/
theorem circleLabelCost_dilation (T a : ℝ) (hT : 0<T) (ha : 0<a) (z : ℝ → ℝ)
    (hz : Continuous z) (s t : Icc (0:ℝ) 1) :
    circleLabelCost T (dilatedPath T a z) (scaleFiniteTime T hT s) (scaleFiniteTime T hT t) =
      a*circleLabelCost 1 z s t := by
  let s₀ : ℝ := s
  let t₀ : ℝ := t
  change (a*z ((s₀*T)/T)+a*z ((t₀*T)/T)-2*max
      (sInf (dilatedPath T a z '' uIcc (s₀*T) (t₀*T)))
      (sInf (dilatedPath T a z '' (Icc 0 (min (s₀*T) (t₀*T)) ∪ Icc (max (s₀*T) (t₀*T)) T)))) =
    a*(z s₀+z t₀-2*max (sInf (z '' uIcc s₀ t₀))
      (sInf (z '' (Icc 0 (min s₀ t₀) ∪ Icc (max s₀ t₀) 1))))
  have hOutside : (Icc 0 (min s₀ t₀) ∪ Icc (max s₀ t₀) 1).Nonempty :=
    ⟨0,Or.inl ⟨le_rfl,le_min s.property.1 t.property.1⟩⟩
  rw [← scaled_innerArc T hT,← scaled_outerArc T hT,scaled_image_inf T a hT ha z hz
      isCompact_uIcc ⟨s₀,left_mem_uIcc⟩,
    scaled_image_inf T a hT ha z hz (isCompact_Icc.union isCompact_Icc) hOutside,
    mul_div_cancel_right₀ _ hT.ne',mul_div_cancel_right₀ _ hT.ne']
  have hMax (x y : ℝ) : a*max x y = max (a*x) (a*y) := (OrderIso.mulLeft₀ a ha).map_sup x y
  rw [← hMax]
  ring

/-- The chain-quotient distances themselves agree under the original
time and label dilation. The height multiplier can be any positive one. -/
theorem finiteCodeProjection_dist_dilation (T a h : ℝ) (hT : 0<T) (ha : 0<a) (hh : 0<h)
    (e z : ℝ → ℝ) (he : Continuous e) (hz : Continuous z) (s t : Icc (0:ℝ) 1) :
    dist (finiteCodeProjection T (dilatedPath T h e) (dilatedPath T a z) (scaleFiniteTime T hT s))
      (finiteCodeProjection T (dilatedPath T h e) (dilatedPath T a z) (scaleFiniteTime T hT t)) =
      a*dist (finiteCodeProjection 1 e z s) (finiteCodeProjection 1 e z t) := by
  have hc := chainEDistance_dilation (finiteTreeSame 1 e) (finiteTreeSame T (dilatedPath T h e))
    (finiteCost 1 z) (finiteCost T (dilatedPath T a z)) (scaleFiniteTime T hT)
    (ENNReal.ofReal a) (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top
    (finiteTreeSame_dilation T h hT hh e he) (fun u v => by
      unfold finiteCost
      rw [circleLabelCost_dilation T a hT ha z hz,ENNReal.ofReal_mul ha.le]) s t
  change (chainEDistance _ _ _ _).toReal = a*(chainEDistance _ _ _ _).toReal
  rw [hc,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le]

end WP.V5.Brownian.TangentCoding
