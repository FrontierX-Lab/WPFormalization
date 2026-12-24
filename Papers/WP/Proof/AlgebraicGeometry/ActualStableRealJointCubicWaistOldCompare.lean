import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleLog

/-! Moving a marked centre strictly inside a loop preserves the logarithmic increment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {L : ℝ} {A B : ℂ} {X D G : ℝ → ℂ}

theorem waist_transfer_log (hL : 0 ≤ L) (hp : X L = X 0)
    (hd : ∀ s ∈ Icc 0 L, ‖B - A‖ < ‖X s - A‖)
    (hD : ContinuousOn D (Icc 0 L))
    (he : ∀ s ∈ Icc 0 L, Complex.exp (D s) = X s - A) :
    ∃ G : ℝ → ℂ, ContinuousOn G (Icc 0 L) ∧
      (∀ s ∈ Icc 0 L, Complex.exp (G s) = X s - B) ∧ G L - G 0 = D L - D 0 := by
  let q (s : ℝ) := 1 - (B - A) / Complex.exp (D s)
  have hq : ContinuousOn q (Icc 0 L) :=
    continuousOn_const.sub (continuousOn_const.div (Complex.continuous_exp.comp_continuousOn hD)
      (fun _ _ => Complex.exp_ne_zero _))
  have hs (s : ℝ) (h : s ∈ Icc 0 L) : q s ∈ Complex.slitPlane := by
    have ht : ‖(B - A) / Complex.exp (D s)‖ < 1 := by
      rw [norm_div,div_lt_one (norm_pos_iff.mpr (Complex.exp_ne_zero _)),he s h]
      exact hd s h
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [show q s = _ from rfl,Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr ((le_abs_self _).trans_lt ((Complex.abs_re_le_norm _).trans_lt ht))
  have hc : ContinuousOn (Complex.log ∘ q) (Icc 0 L) :=
    fun s h => (Complex.contDiffAt_log (n := 1) (hs s h)).continuousAt.comp_continuousWithinAt
      (hq s h)
  refine ⟨D + Complex.log ∘ q,hD.add hc,?_,?_⟩
  · intro s h
    rw [Pi.add_apply,Function.comp_apply,Complex.exp_add,Complex.exp_log
      (Complex.slitPlane_ne_zero (hs s h))]
    unfold q
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (Complex.exp_ne_zero _),he s h]
    ring
  have h₁ : q L = q 0 := by
    unfold q
    rw [he L (right_mem_Icc.mpr hL),he 0 (left_mem_Icc.mpr hL),hp]
  rw [Pi.add_apply,Pi.add_apply,Function.comp_apply,Function.comp_apply,h₁,add_sub_add_right_eq_sub]

theorem waist_same_increment (hL : 0 ≤ L) (hp : X L = X 0)
    (hd : ∀ s ∈ Icc 0 L, ‖B - A‖ < ‖X s - A‖)
    (hD : ContinuousOn D (Icc 0 L)) (he : ∀ s ∈ Icc 0 L, Complex.exp (D s) = X s - A)
    (hG : ContinuousOn G (Icc 0 L)) (hf : ∀ s ∈ Icc 0 L, Complex.exp (G s) = X s - B) :
    G L - G 0 = D L - D 0 := by
  obtain ⟨J,hJ,hj,hh⟩ := waist_transfer_log hL hp hd hD he
  have hu (s : ℝ) (hs : s ∈ Icc 0 L) : Complex.exp ((G - J) s) = 1 := by
    rw [Pi.sub_apply,Complex.exp_sub,hf s hs,← hj s hs,div_self (Complex.exp_ne_zero _)]
  have hv : G L - J L = G 0 - J 0 := Complex.isCoveringMap_exp.constOn_of_comp
    isPreconnected_Icc (hG.sub hJ)
    (fun u hu' v hv' => Subtype.ext ((hu u hu').trans (hu v hv').symm))
    (right_mem_Icc.mpr hL) (left_mem_Icc.mpr hL)
  rw [← hh]
  calc
    G L - G 0 = (G L - J L) - (G 0 - J 0) + (J L - J 0) := by abel
    _ = _ := by rw [hv,sub_self,zero_add]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
