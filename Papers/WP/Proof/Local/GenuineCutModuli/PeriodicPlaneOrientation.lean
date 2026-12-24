import Papers.WP.Proof.Local.GenuineCutModuli.PeriodicPlaneFarEnds

/-! The signed period determines the transverse ends of an oriented periodic homeomorphism. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped unitInterval

namespace WP.Topology.FreePuncturedWinding

private def planeScale (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : ℂ ≃ₜ ℂ :=
  let E := Complex.equivRealProdCLM.toHomeomorph
  E.trans (((Homeomorph.mulLeft₀ a ha).prodCongr (Homeomorph.mulLeft₀ b hb)).trans E.symm)

private theorem planeScale_re (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    (planeScale a b ha hb z).re = a*z.re := rfl

private theorem planeScale_im (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    (planeScale a b ha hb z).im = b*z.im := rfl

/-- For an oriented planar homeomorphism respecting an actual cyclic
translation, the longitudinal period sign is the transverse sign sufficiently
far from its moving vertical line. The line itself can be bent arbitrarily. -/
theorem periodic_plane_transverse_sign_of_isotopy (H : ℂ ≃ₜ ℂ) (h₀ : H 0 = 0)
    (I₀ : unitInterval → ℂ ≃ₜ ℂ) (hI : Continuous fun p : unitInterval × ℂ => I₀ p.1 p.2)
    (hStart : I₀ 0 = Homeomorph.refl ℂ) (hEnd : I₀ 1 = H)
    (L B : ℝ) (hL : 0 < L) (hB : B ≠ 0)
    (hP : ∀ z, H (planeVerticalTranslation L z) = planeVerticalTranslation B (H z)) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < |z.re| → 0 < (B*z.re)*(H z).re := by
  obtain ⟨R,hR,e,he,hFar⟩ := far_ends_have_one_sign H L B hL hB hP
  let A : ℝ := B/L
  have hA : A ≠ 0 := div_ne_zero hB hL.ne'
  have hAL : A*L = B := div_mul_cancel₀ _ hL.ne'
  let s : ℝ := if 0 < A then 1 else -1
  have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp
  have hAs : A = |A| * s := by
    rcases lt_or_gt_of_ne hA with hn | hp
    · simp [s,hn.not_gt,abs_of_neg hn]
    · simp [s,hp,abs_of_pos hp]
  let N := 2*R+2
  have hN : 0 < N := by dsimp [N]; linarith only [hR]
  let f (z : ℂ) := (H z).im-A*z.im
  have hf : Continuous f := (Complex.continuous_im.comp H.continuous).sub
    (continuous_const.mul Complex.continuous_im)
  have hfP (x : ℝ) : Periodic (fun y : ℝ => f ⟨x,y⟩) L := by
    intro y
    have h := congrArg Complex.im (hP ⟨x,y⟩)
    change (H ⟨x,y+L⟩).im = (H ⟨x,y⟩).im+B at h
    change (H ⟨x,y+L⟩).im-A*(y+L) = (H ⟨x,y⟩).im-A*y
    rw [h,mul_add,hAL]
    ring
  obtain ⟨D,hD⟩ := abs_le_on_plane_periodic_strip f hf L hL hfP (-N) N
  let T := 2*(|D|+1)/|A|
  have hT : 0 < T := by dsimp [T]; exact div_pos (by positivity) (abs_pos.mpr hA)
  have hTmul : |A| * T = 2*(|D|+1) := by
    dsimp [T]
    rw [mul_comm,div_mul_cancel₀ _ (abs_ne_zero.mpr hA)]
  let Nₜ (t : unitInterval) : ℝ := (1-t.val) + t.val*N
  let Tₜ (t : unitInterval) : ℝ := (1-t.val) + t.val*T
  have hNₜ (t : unitInterval) : 0 < Nₜ t := by
    dsimp [Nₜ]
    rcases eq_or_lt_of_le t.property.1 with ht | ht
    · rw [← ht]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos ht hN)
  have hTₜ (t : unitInterval) : 0 < Tₜ t := by
    dsimp [Tₜ]
    rcases eq_or_lt_of_le t.property.1 with ht | ht
    · rw [← ht]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos ht hT)
  let S (t : unitInterval) : ℂ ≃ₜ ℂ := planeScale (Nₜ t) (Tₜ t) (hNₜ t).ne' (hTₜ t).ne'
  let J (t : unitInterval) : ℂ ≃ₜ ℂ := (S t).trans (I₀ t)
  let K : ℂ ≃ₜ ℂ := (planeScale N T hN.ne' hT.ne').trans H
  have hS₀ : S 0 = Homeomorph.refl ℂ := by
    ext z
    apply Complex.ext
    · change (planeScale _ _ _ _ z).re = z.re
      rw [planeScale_re]
      simp [Nₜ]
    · change (planeScale _ _ _ _ z).im = z.im
      rw [planeScale_im]
      simp [Tₜ]
  have hS₁ : S 1 = planeScale N T hN.ne' hT.ne' := by
    ext z
    apply Complex.ext
    · simp [S,planeScale_re,Nₜ]
    · simp [S,planeScale_im,Tₜ]
  have hJ₀ : J 0 = Homeomorph.refl ℂ := by
    rw [show J 0 = (S 0).trans (I₀ 0) from rfl,hS₀,hStart]
    rfl
  have hJ₁ : J 1 = K := by simp [J,hS₁,hEnd,K]
  have hJC : Continuous (fun p : unitInterval × ℂ => J p.1 p.2) := by
    have hNc : Continuous Nₜ := (continuous_const.sub continuous_subtype_val).add
      (continuous_subtype_val.mul continuous_const)
    have hTc : Continuous Tₜ := (continuous_const.sub continuous_subtype_val).add
      (continuous_subtype_val.mul continuous_const)
    have hS : Continuous (fun p : unitInterval × ℂ => S p.1 p.2) := by
      let g (p : unitInterval × ℂ) := (Nₜ p.1*p.2.re,Tₜ p.1*p.2.im)
      have hg : Continuous g := ((hNc.comp continuous_fst).mul (Complex.continuous_re.comp continuous_snd)).prodMk
        ((hTc.comp continuous_fst).mul (Complex.continuous_im.comp continuous_snd))
      exact Complex.equivRealProdCLM.symm.continuous.comp hg
    exact hI.comp (continuous_fst.prodMk hS)
  have hK₀ : K 0 = 0 := by
    have hE : planeScale N T hN.ne' hT.ne' 0 = 0 := by apply Complex.ext <;>
      simp [planeScale_re,planeScale_im]
    change H (planeScale N T hN.ne' hT.ne' 0) = 0
    rwa [hE]
  have hSigns (z : Circle) : 0 < (e*(z : ℂ).re)*(K z).re ∨
      0 < (s*(z : ℂ).im)*(K z).im := by
    let w : ℂ := planeScale N T hN.ne' hT.ne' z
    have hwr : w.re = N*(z : ℂ).re := planeScale_re _ _ _ _ _
    have hwi : w.im = T*(z : ℂ).im := planeScale_im _ _ _ _ _
    by_cases hW : R < |w.re|
    · left
      change 0 < (e*(z : ℂ).re)*(H w).re
      have h := hFar w hW
      rw [hwr,show (e*(N*(z : ℂ).re))*(H w).re = N*((e*(z : ℂ).re)*(H w).re) by ring] at h
      exact (mul_pos_iff.mp h).resolve_right (fun ht => hN.not_gt ht.1) |>.2
    · right
      have hzr : |(z : ℂ).re| < 1/2 := by
        have hw := le_of_not_gt hW
        rw [hwr,abs_mul,abs_of_pos hN] at hw
        by_contra! hn
        dsimp [N] at hw
        nlinarith only [hw,hR,hn,mul_nonneg hR.le (sub_nonneg.mpr hn)]
      have hzi : 1/2 < |(z : ℂ).im| := by
        by_contra! hi
        have hn := Complex.normSq_eq_norm_sq (z : ℂ)
        rw [Complex.normSq_apply, Circle.norm_coe] at hn
        have hr2 := (sq_le_sq₀ (abs_nonneg (z : ℂ).re) (by norm_num : (0:ℝ) ≤ 1/2)).mpr hzr.le
        have hi2 := (sq_le_sq₀ (abs_nonneg (z : ℂ).im) (by norm_num : (0:ℝ) ≤ 1/2)).mpr hi
        rw [sq_abs] at hr2 hi2
        nlinarith only [hn,hr2,hi2]
      have hwN : w.re ∈ Icc (-N) N := abs_le.mp (by
        rw [hwr,abs_mul,abs_of_pos hN]
        exact mul_le_of_le_one_right hN.le (hzr.le.trans (by norm_num)))
      have hsmall := abs_le.mp (hD w hwN)
      have hlarge : D < |A*w.im| := by
        rw [hwi,abs_mul,abs_mul,abs_of_pos hT,← mul_assoc,hTmul]
        nlinarith only [hzi,le_abs_self D,mul_nonneg (abs_nonneg D) (sub_nonneg.mpr hzi.le)]
      have hTrend : A*w.im = (|A| * T)*(s*(z : ℂ).im) := by
        rw [hwi]
        nth_rw 1 [hAs]
        ring
      change 0 < (s*(z : ℂ).im)*(H w).im
      have hs0 : s ≠ 0 := by rcases hs with h | h <;> norm_num [h]
      have hz0 : (z : ℂ).im ≠ 0 := abs_pos.mp (lt_trans (by norm_num) hzi)
      rcases lt_or_gt_of_ne (mul_ne_zero hs0 hz0) with hn | hp
      · have hTN : A*w.im < 0 := by
          rw [hTrend]
          exact mul_neg_of_pos_of_neg (mul_pos (abs_pos.mpr hA) hT) hn
        rw [abs_of_neg hTN] at hlarge
        exact mul_pos_of_neg_of_neg hn (by dsimp [f] at hsmall; linarith only [hsmall.2,hlarge])
      · have hTP : 0 < A*w.im := by
          rw [hTrend]
          exact mul_pos (mul_pos (abs_pos.mpr hA) hT) hp
        rw [abs_of_pos hTP] at hlarge
        exact mul_pos hp (by dsimp [f] at hsmall; linarith only [hsmall.1,hlarge])
  have hES : e = s := plane_coordinate_signs_eq_of_circle K hK₀ J hJC hJ₀ hJ₁ e s he hs hSigns
  refine ⟨R,hR,fun z hz => ?_⟩
  have hL' : B = (L* |A|)*s := hAL.symm.trans ((congrArg (· * L) hAs).trans (by ring))
  rw [hL',show ((L* |A|)*s*z.re)*(H z).re = (L* |A|)*((s*z.re)*(H z).re) by ring]
  exact mul_pos (mul_pos hL (abs_pos.mpr hA)) (hES ▸ hFar z hz)

end WP.Topology.FreePuncturedWinding
