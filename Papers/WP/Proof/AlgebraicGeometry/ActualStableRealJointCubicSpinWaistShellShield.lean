import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistShell
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspSubGreen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspAnnulusAway

/-! An integrable bound for first-order pairings against a locally L² field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville.Puncture

local notation "Δ" => mirror ((1, Complex.I) : ℂ × ℂ)

variable {w : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}

theorem dz_outside (hz : z ∉ tsupport w) : dz Δ (asComplex w) z = 0 := by
  have he : asComplex w =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with t ht
    simp [asComplex,show w t = 0 from ht]
  rw [dz_congr he]
  simp [dz,rd]

theorem shield_dz_continuous (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → SmoothAt f z) (j : ℕ) :
    Continuous (fun z => (dz Δ (asComplex (shield w j)) z * f z).im) := by
  have hs : FibreIntegral.Test (shield w j) :=
    ⟨hw.smooth.mul (annulus_smooth (by positivity)),hw.compact.mul_right⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p ∈ tsupport (shield w j)
  · have h := shield_support w j hp
    exact Complex.continuous_im.continuousAt.comp
      ((dz_smooth (asComplex_smooth hs.smooth.contDiffAt) Δ).continuousAt.mul
        (hf p h.1 h.2).continuousAt)
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [(isClosed_tsupport (shield w j)).isOpen_compl.eventually_mem hp] with z hz
  rw [dz_outside hz,zero_mul,Complex.zero_im]

theorem shell_product_le (hw : FibreIntegral.Test w) (n : ℕ) (z : ℂ)
    {G : ℝ} (hG : ‖dz Δ (asComplex (annulus ((n : ℝ) + 1))) z‖ ^ 2 ≤ G) (c : ℂ) :
    ‖(dz Δ (asComplex (shield w n)) z * c).im‖ ≤
      ‖dz Δ (asComplex w) z‖ ^ 2 + ‖G‖ * ‖w z‖ ^ 2 + ‖c‖ ^ 2 := by
  let a := (n : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have he : asComplex (shield w n) = asComplex w * asComplex (annulus a) := by
    ext z
    simp only [asComplex,shield,Pi.mul_apply,Complex.ofReal_mul,a]
  have hu : ‖asComplex (annulus a) z‖ ≤ 1 := by
    rw [asComplex,Complex.norm_real,Real.norm_of_nonneg (annulus_range a z).1]
    exact (annulus_range a z).2
  rw [Real.norm_eq_abs,he,dz_mul _ (asComplex_smooth hw.smooth.contDiffAt)
    (asComplex_smooth (annulus_smooth ha).contDiffAt)]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_mul,norm_mul,show ‖asComplex w z‖ = ‖w z‖ from Complex.norm_real _]
  refine (mul_le_mul_of_nonneg_right (add_le_add_left
    (mul_le_of_le_one_right (norm_nonneg _) hu) _) (norm_nonneg _)).trans ?_
  have ht : (‖w z‖ * ‖dz Δ (asComplex (annulus a)) z‖) ^ 2 ≤ ‖G‖ * ‖w z‖ ^ 2 := by
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (hG.trans (le_abs_self _)) (sq_nonneg _)
  nlinarith only [ht,sq_nonneg (‖dz Δ (asComplex w) z‖ - ‖c‖),
    sq_nonneg (‖w z‖ * ‖dz Δ (asComplex (annulus a)) z‖ - ‖c‖),
    sq_nonneg ‖dz Δ (asComplex w) z‖,sq_nonneg (‖w z‖ * ‖dz Δ (asComplex (annulus a)) z‖)]

theorem shield_dz_majorant (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → SmoothAt f z)
    (hi : ∃ r > 0, IntegrableOn (fun z => ‖f z‖ ^ 2) (ball 0 r)) :
    ∃ (N : ℕ) (H : ℂ → ℝ), Integrable H ∧ ∀ j : ℕ, ∀ z : ℂ, z ≠ 0 →
      ‖(dz Δ (asComplex (shield w (N + j))) z * f z).im‖ ≤ H z := by
  obtain ⟨r,hr,hi⟩ := hi
  let s := min r 1 / 2
  have hs : 0 < s := by unfold s; positivity
  have hu : s < min r 1 := half_lt_self (by positivity)
  let D := closedBall (0 : ℂ) s
  let K := tsupport w \ ball (0 : ℂ) s
  have hD : IsCompact D := isCompact_closedBall _ _
  have hK : IsCompact K := (show IsCompact (tsupport w) from hw.compact).diff isOpen_ball
  have hn (z) (hz : z ∈ K) : z ≠ 0 := fun he => hz.2 (he.symm ▸ mem_ball_self hs)
  obtain ⟨G,hG,hg⟩ := annulus_dz_majorant (hu.trans_le (min_le_right _ _))
  let A := fun z => ‖dz Δ (asComplex w) z‖ ^ 2 + ‖G z‖ * ‖w z‖ ^ 2 + ‖f z‖ ^ 2
  let B := fun z => ‖(dz Δ (asComplex w) z * f z).im‖
  have hd : Continuous (dz Δ (asComplex w)) := continuous_iff_continuousAt.mpr
    fun _ => (dz_smooth (asComplex_smooth hw.smooth.contDiffAt) Δ).continuousAt
  have hG' : IntegrableOn (fun z => ‖G z‖) D := hG.norm
  have hA : IntegrableOn A D :=
    (((hd.norm.pow 2).continuousOn.integrableOn_compact hD).add
      (hG'.mul_continuousOn (hw.smooth.continuous.norm.pow 2).continuousOn hD)).add
      (hi.mono_set (closedBall_subset_ball (hu.trans_le (min_le_left _ _))))
  have hc : ContinuousOn f K := fun z hz => (hf z hz.1 (hn z hz)).continuousAt.continuousWithinAt
  have hB : IntegrableOn B K :=
    ((Complex.continuous_im.comp_continuousOn (hd.continuousOn.mul hc)).norm)
      |>.integrableOn_compact hK
  have h₀ : 0 ∉ K := fun h => h.2 (mem_ball_self hs)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (annulus_away hK h₀)
  refine ⟨N,D.indicator A + K.indicator B,
    ((integrable_indicator_iff hD.measurableSet).mpr hA).add
      ((integrable_indicator_iff hK.measurableSet).mpr hB),fun j z hz => ?_⟩
  have hp : 0 ≤ D.indicator A z :=
    indicator_nonneg (fun _ _ => by unfold A; positivity) _
  have hq : 0 ≤ K.indicator B z := indicator_nonneg (fun _ _ => norm_nonneg _) _
  rw [Pi.add_apply]
  by_cases h : z ∈ ball (0 : ℂ) s
  · refine le_add_of_le_of_nonneg ?_ hq
    rw [indicator_of_mem (show z ∈ D from ball_subset_closedBall h)]
    exact shell_product_le hw _ z (hg _ z hz (ball_subset_closedBall h)) _
  by_cases ht : z ∈ tsupport (shield w (N + j))
  · have hk : z ∈ K := ⟨(shield_support w _ ht).1,h⟩
    have he : asComplex (shield w (N + j)) =ᶠ[𝓝 z] asComplex w := by
      filter_upwards [hN _ (Nat.le_add_right N j) z hk] with y hy
      exact congrArg Complex.ofReal ((congrArg (w y * ·) hy).trans (mul_one _))
    rw [dz_congr he,indicator_of_mem hk]
    exact le_add_of_nonneg_left hp
  rw [dz_outside ht,zero_mul,Complex.zero_im,norm_zero]
  exact add_nonneg hp hq

end Physical.Liouville.Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
