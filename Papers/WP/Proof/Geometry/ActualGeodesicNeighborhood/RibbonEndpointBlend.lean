import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! End rails described in the common affine lifted edge coordinates can
be joined to the central rectangular rail. Clamping the two endpoint
parameters extends only their displacement, while the original center
point is retained at every parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

/-- Weight one near the left vertex and zero past its chosen overlap. -/
def ribbonLeftWeight (l t : ℝ) : ℝ := Real.smoothTransition (2 * (l-t) / l)

/-- Weight one near the right vertex and zero before its chosen overlap. -/
def ribbonRightWeight (h t : ℝ) : ℝ := Real.smoothTransition (2 * (t-h) / (1-h))

theorem ribbonLeftWeight_contDiff (l : ℝ) : ContDiff ℝ 1 (ribbonLeftWeight l) := by
  exact (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)

theorem ribbonRightWeight_contDiff (h : ℝ) : ContDiff ℝ 1 (ribbonRightWeight h) := by
  exact (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)

theorem ribbonLeftWeight_eq_zero (l t : ℝ) (hl : 0 < l) (ht : l ≤ t) : ribbonLeftWeight l t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)

theorem ribbonLeftWeight_eq_one (l t : ℝ) (hl : 0 < l) (ht : t ≤ l / 2) : ribbonLeftWeight l t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hl).mpr (by linarith))

theorem ribbonRightWeight_eq_zero (h t : ℝ) (hh : h < 1) (ht : t ≤ h) : ribbonRightWeight h t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hh).le)

theorem ribbonRightWeight_eq_one (h t : ℝ) (hh : h < 1) (ht : (h+1)/2 ≤ t) : ribbonRightWeight h t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hh)).mpr (by linarith))

theorem ribbon_weights_nonnegative (l h t : ℝ) (hl : 0 < l) (hh : h < 1) (hOrder : l ≤ h) :
    0 ≤ ribbonLeftWeight l t ∧ 0 ≤ ribbonRightWeight h t ∧
      0 ≤ 1 - ribbonLeftWeight l t - ribbonRightWeight h t := by
  have hL : 0 ≤ ribbonLeftWeight l t := Real.smoothTransition.nonneg _
  have hR : 0 ≤ ribbonRightWeight h t := Real.smoothTransition.nonneg _
  have hL1 : ribbonLeftWeight l t ≤ 1 := Real.smoothTransition.le_one _
  have hR1 : ribbonRightWeight h t ≤ 1 := Real.smoothTransition.le_one _
  refine ⟨hL,hR,?_⟩
  rcases le_total t h with hle | hge
  · rw [ribbonRightWeight_eq_zero h t hh hle,sub_zero]
    exact sub_nonneg.mpr hL1
  · rw [ribbonLeftWeight_eq_zero l t hl (hOrder.trans hge),sub_zero]
    exact sub_nonneg.mpr hR1

private def clampToLeft (l : ℝ) (hl : 0 ≤ l) (t : I) : Icc (0 : ℝ) l :=
  ⟨min t.val l,le_min t.property.1 hl,min_le_right _ _⟩

private def clampToRight (h : ℝ) (hh : h ≤ 1) (t : I) : Icc h (1 : ℝ) :=
  ⟨max t.val h,le_max_right _ _,max_le t.property.2 hh⟩

/-- Glue the two literal endpoint rails to one continuous strip in the
common affine edge coordinates, preserving the original floor and the
strict positive side. The collars are unchanged on both end intervals. -/
theorem exists_ribbon_endpoint_blend
    (l h : ℝ) (hl : 0 < l) (hh : h < 1) (hOrder : l ≤ h)
    (L : C(Icc (0 : ℝ) l × I,ℝ × ℝ)) (R : C(Icc h (1 : ℝ) × I,ℝ × ℝ))
    (hL₀ : ∀ t, L (t,0) = (t.val,0)) (hR₀ : ∀ t, R (t,0) = (t.val,0))
    (hLPos : ∀ (t : Icc (0 : ℝ) l) (r : I), 0 < t.val → 0 < r.val → 0 < (L (t,r)).2)
    (hRPos : ∀ (t : Icc h (1 : ℝ)) (r : I), t.val < 1 → 0 < r.val → 0 < (R (t,r)).2) :
    ∃ F : C(I × I,ℝ × ℝ), (∀ t, F (t,0) = (t.val,0)) ∧
      (∀ t (r : I), 0 < t.val → t.val < 1 → 0 < r.val → 0 < (F (t,r)).2) ∧
      (∀ (t : I) (r : I) (ht : t.val ≤ l/2), F (t,r) = L (⟨t.val,t.property.1,by linarith⟩,r)) ∧
      (∀ (t : I) (r : I) (ht : (h+1)/2 ≤ t.val), F (t,r) = R (⟨t.val,by linarith,t.property.2⟩,r)) ∧
      ∀ (t r : I), l ≤ t.val → t.val ≤ h → F (t,r) = (t.val,r.val) := by
  let u := clampToLeft l hl.le
  let v := clampToRight h hh.le
  have hu : Continuous u := (continuous_subtype_val.min continuous_const).subtype_mk _
  have hv : Continuous v := (continuous_subtype_val.max continuous_const).subtype_mk _
  let L' (p : I × I) := L (u p.1,p.2) + (p.1.val-(u p.1).val,0)
  let R' (p : I × I) := R (v p.1,p.2) + (p.1.val-(v p.1).val,0)
  let M (p : I × I) : ℝ × ℝ := (p.1.val,p.2.val)
  let a (p : I × I) := ribbonLeftWeight l p.1.val
  let b (p : I × I) := ribbonRightWeight h p.1.val
  have hL' : Continuous L' := (L.continuous.comp ((hu.comp continuous_fst).prodMk continuous_snd)).add
    (((continuous_subtype_val.comp continuous_fst).sub
      ((continuous_subtype_val.comp hu).comp continuous_fst)).prodMk continuous_const)
  have hR' : Continuous R' := (R.continuous.comp ((hv.comp continuous_fst).prodMk continuous_snd)).add
    (((continuous_subtype_val.comp continuous_fst).sub
      ((continuous_subtype_val.comp hv).comp continuous_fst)).prodMk continuous_const)
  have hM : Continuous M := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have ha : Continuous a := (ribbonLeftWeight_contDiff l).continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hb : Continuous b := (ribbonRightWeight_contDiff h).continuous.comp (continuous_subtype_val.comp continuous_fst)
  let F : C(I × I,ℝ × ℝ) := ⟨fun p => (1-a p-b p) • M p + a p • L' p + b p • R' p,
    ((((continuous_const.sub ha).sub hb).smul hM).add (ha.smul hL')).add (hb.smul hR')⟩
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro t
    have hl' : L' (t,0) = (t.val,0) := by
      change L (u t,0) + (t.val-(u t).val,0) = _
      rw [hL₀]
      apply Prod.ext <;> simp
    have hr' : R' (t,0) = (t.val,0) := by
      change R (v t,0) + (t.val-(v t).val,0) = _
      rw [hR₀]
      apply Prod.ext <;> simp
    change (1-a (t,0)-b (t,0)) • (t.val,(0:ℝ)) + a (t,0) • L' (t,0) + b (t,0) • R' (t,0) = _
    rw [hl',hr',←add_smul,←add_smul]
    norm_num <;> ring
  · intro t r ht₀ ht₁ hr
    let p := (t,r)
    obtain ⟨ha₀,hb₀,hc₀⟩ := ribbon_weights_nonnegative l h t.val hl hh hOrder
    have huPos : 0 < (u t).val := lt_min ht₀ hl
    have hvPos : (v t).val < 1 := max_lt ht₁ hh
    have hPL : 0 < (L' p).2 := by dsimp [L',p]; simpa using hLPos (u t) r huPos hr
    have hPR : 0 < (R' p).2 := by dsimp [R',p]; simpa using hRPos (v t) r hvPos hr
    change 0 < (1-a p-b p) * r.val + a p * (L' p).2 + b p * (R' p).2
    have hC : 0 ≤ (1-a p-b p) * r.val := mul_nonneg hc₀ hr.le
    have hL : 0 ≤ a p * (L' p).2 := mul_nonneg ha₀ hPL.le
    have hR : 0 ≤ b p * (R' p).2 := mul_nonneg hb₀ hPR.le
    rcases eq_or_lt_of_le ha₀ with h | h
    · rcases eq_or_lt_of_le hb₀ with h' | h'
      · have haZ : a p = 0 := h.symm
        have hbZ : b p = 0 := h'.symm
        simpa only [haZ,hbZ,sub_zero,one_mul,zero_mul,add_zero] using hr
      · exact add_pos_of_nonneg_of_pos (add_nonneg hC hL) (mul_pos h' hPR)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hC (mul_pos h hPL)) hR
  · intro t r ht
    have htL : t.val ≤ l := by linarith
    have htR : t.val ≤ h := htL.trans hOrder
    have hLeft : (u t) = ⟨t.val,t.property.1,htL⟩ := Subtype.ext (min_eq_left htL)
    change (1-ribbonLeftWeight l t.val-ribbonRightWeight h t.val) • M (t,r) +
      ribbonLeftWeight l t.val • L' (t,r) + ribbonRightWeight h t.val • R' (t,r) = _
    rw [ribbonLeftWeight_eq_one l t.val hl ht,ribbonRightWeight_eq_zero h t.val hh htR]
    simp only [sub_self,sub_zero,zero_smul,one_smul,zero_add,add_zero]
    change L (u t,r) + (t.val-(u t).val,0) = _
    rw [hLeft,sub_self]
    simp
  · intro t r ht
    have htH : h ≤ t.val := by linarith
    have htL : l ≤ t.val := hOrder.trans htH
    have hRight : (v t) = ⟨t.val,htH,t.property.2⟩ := Subtype.ext (max_eq_left htH)
    change (1-ribbonLeftWeight l t.val-ribbonRightWeight h t.val) • M (t,r) +
      ribbonLeftWeight l t.val • L' (t,r) + ribbonRightWeight h t.val • R' (t,r) = _
    rw [ribbonLeftWeight_eq_zero l t.val hl htL,ribbonRightWeight_eq_one h t.val hh ht]
    simp only [sub_zero,sub_self,zero_smul,one_smul,zero_add]
    change R (v t,r) + (t.val-(v t).val,0) = _
    rw [hRight,sub_self]
    simp
  · intro t r ht₁ ht₂
    change (1-ribbonLeftWeight l t.val-ribbonRightWeight h t.val) • M (t,r) +
      ribbonLeftWeight l t.val • L' (t,r) + ribbonRightWeight h t.val • R' (t,r) = _
    rw [ribbonLeftWeight_eq_zero l t.val hl ht₁,ribbonRightWeight_eq_zero h t.val hh ht₂]
    simp [M]

end WP.V5.Stage1.GeodesicNeighborhood
