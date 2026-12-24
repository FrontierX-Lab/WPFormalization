import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The mean of a continuous function agrees for all its positive real periods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


theorem integral_shift {f : ℝ → ℝ} {k : ℝ} (hp : Periodic f k) (t : ℝ) :
    (∫ s in (0 : ℝ)..k, f (s + t)) = ∫ s in (0 : ℝ)..k, f s := by
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm k t]
  simpa only [zero_add] using hp.intervalIntegral_add_eq t 0

theorem mean_unique {f : ℝ → ℝ} {k l : ℝ} (hc : Continuous f)
    (hk : 0 < k) (hl : 0 < l) (hp : Periodic f k) (hq : Periodic f l) :
    (∫ s in (0 : ℝ)..k, f s) / k = (∫ s in (0 : ℝ)..l, f s) / l := by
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
    exact integral_shift hq x
  simp only [hz,integral_shift hp,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at he
  rw [div_eq_div_iff hk.ne' hl.ne',mul_comm,mul_comm _ k]
  exact he.symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
