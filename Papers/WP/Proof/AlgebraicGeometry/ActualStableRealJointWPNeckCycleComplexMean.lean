import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleIntegral

/-! Complex interval averages agree for different positive periods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


theorem shift_integral_complex {f : ℝ → ℂ} {k : ℝ} (hp : Periodic f k) (t : ℝ) :
    (∫ s in (0 : ℝ)..k, f (s + t)) = ∫ s in (0 : ℝ)..k, f s := by
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm k t]
  simpa only [zero_add] using hp.intervalIntegral_add_eq t 0

theorem unique_integral_complex {f : ℝ → ℂ} {k l : ℝ} (hc : Continuous f)
    (hk : 0 < k) (hl : 0 < l) (hp : Periodic f k) (hq : Periodic f l) :
    (∫ s in (0 : ℝ)..k, f s) / (k : ℂ) = (∫ s in (0 : ℝ)..l, f s) / (l : ℂ) := by
  have hh : IntegrableOn (fun z : ℝ × ℝ => f (z.1 + z.2))
      (uIoc (0:ℝ) k ×ˢ uIoc (0:ℝ) l) := by
    refine (ContinuousOn.integrableOn_compact (K := uIcc (0:ℝ) k ×ˢ uIcc (0:ℝ) l)
      (isCompact_uIcc.prod isCompact_uIcc)
      (hc.comp (continuous_fst.add continuous_snd)).continuousOn).mono_set ?_
    exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  have he := intervalIntegral_intervalIntegral_swap (a := 0) (b := k) (c := 0) (d := l)
    (F := fun x y => f (x + y)) hh
  have hz (x : ℝ) : (∫ y in (0:ℝ)..l, f (x + y)) = ∫ y in (0:ℝ)..l, f y := by
    simp_rw [add_comm x]
    exact shift_integral_complex hq x
  simp only [hz,shift_integral_complex hp,
    intervalIntegral.integral_const,sub_zero,Complex.real_smul] at he
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr hk.ne') (Complex.ofReal_ne_zero.mpr hl.ne'),
    mul_comm,mul_comm _ (k : ℂ)]
  exact he.symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
