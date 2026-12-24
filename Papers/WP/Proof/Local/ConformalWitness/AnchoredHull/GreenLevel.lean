import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The reciprocal Green-level estimate in (X.7). The monotone
derivative-integral theorem handles a null set of exceptional levels
without requiring differentiability at every level. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory Filter
open scoped Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

/-- The exact anchored Green superlevel bound from the paper's differential
inequality at almost every positive level above the area threshold. -/
theorem anchored_green_level_bound (v : ℝ → ℝ) (V κ : ℝ) (hV : 0 < V) (hκ : 0 < κ)
    (hv : AntitoneOn v (Ici 0))
    (hDiff : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      V ≤ v x → ∃ d : ℝ, HasDerivAt v d x ∧ κ ^ 2 * v x ^ 2 ≤ -d)
    (t : ℝ) (ht : 0 < t) :
    v t ≤ max V (κ ^ 2 * t)⁻¹ := by
  by_cases hsmall : v t ≤ V
  · exact hsmall.trans (le_max_left _ _)
  let f (x : ℝ) := (v x)⁻¹
  have hPos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) : 0 < v x :=
    hV.trans_le ((le_of_not_ge hsmall).trans (hv hx.1 ht.le hx.2))
  have hMono : MonotoneOn f (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    intro x hx y hy hxy
    have hh := one_div_le_one_div_of_le (hPos y hy) (hv hx.1 hy.1 hxy)
    simpa only [f, one_div] using hh
  have hInt := hMono.intervalIntegrable_deriv
  have hd := hMono.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (hMono (by simp [ht.le]) (by simp [ht.le]) ht.le))] at hd
  have hAE : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) t), κ ^ 2 ≤ deriv f x := by
    have hs : Ioc (0 : ℝ) t ⊆ Ioi 0 := fun _ hx => hx.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hDiff,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) t) measurableSet_Ioc]
      with x hx hxI
    have hxB : V ≤ v x := (le_of_not_ge hsmall).trans (hv hxI.1.le ht.le hxI.2)
    obtain ⟨d, hd, hb⟩ := hx hxB
    have hp := hPos x ⟨hxI.1.le, hxI.2⟩
    have hDeriv : HasDerivAt f (-d / v x ^ 2) x := hd.inv hp.ne'
    rw [hDeriv.deriv]
    exact (le_div_iff₀ (sq_pos_of_pos hp)).mpr hb
  have hSlope : (∫ _x in (0 : ℝ)..t, κ ^ 2) ≤ ∫ x in (0 : ℝ)..t, deriv f x := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact setIntegral_mono_ae_restrict intervalIntegrable_const.1 hInt.1 hAE
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hSlope
  have h0 : 0 ≤ f 0 := inv_nonneg.mpr (hPos 0 ⟨le_rfl, ht.le⟩).le
  have hRecip : κ ^ 2 * t ≤ (v t)⁻¹ := by
    rw [mul_comm] at hSlope
    have hh := hSlope.trans hd.2
    change κ ^ 2 * t ≤ f t
    linarith only [h0, hh]
  apply le_max_of_le_right
  rw [← one_div, le_div_iff₀ (by positivity)]
  rw [← one_div, le_div_iff₀ (hPos t ⟨ht.le, le_rfl⟩)] at hRecip
  simpa only [mul_comm] using hRecip

end WP.V5.Local.ConformalWitness.AnchoredHull
