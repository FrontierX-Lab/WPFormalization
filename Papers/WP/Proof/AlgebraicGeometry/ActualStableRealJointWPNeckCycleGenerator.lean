import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleLog
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionCoordinates
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Covering.Quotient

/-! The logarithm of a positive section meridian acquires precisely two pi i. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open WP.CircleLift WP.Topology.PlanarJordanBridge
open Surface.Sphere.Monodromy

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


open scoped unitInterval

theorem phase_of_log {a w : ℂ} (hw : w ≠ 0) (he : Complex.exp a = w) :
    phase w hw = Circle.exp a.im := by
  apply Circle.ext
  rw [phase_coe, ← he,Complex.norm_exp,Circle.coe_exp, Complex.ofReal_exp,
    div_eq_iff (Complex.exp_ne_zero _), ← Complex.exp_add]
  exact congrArg Complex.exp (by rw [add_comm, Complex.re_add_im])

theorem generator_log {f : Circle → ℂ} (hc : Continuous f) (hn : ∀ z, f z ≠ 0)
    (ht : turn f hc hn = 1) :
    ∃ H : ℝ → ℂ, Continuous H ∧ (∀ t, Complex.exp (H t) = f (circleParam t)) ∧
      ∀ t, H (t + 1) = H t + Ω := by
  have hp : Periodic (fun t => f (circleParam t)) 1 :=
    fun t => congrArg f (param_period t)
  obtain ⟨H,n,hH,he,hn'⟩ := periodic_log (hc.comp continuous_circleParam)
    (fun t => hn _) hp
  let p := normalizedLoop (phaseMap (⟨f,hc⟩ : C(Circle,ℂ)) hn)
  have hz : (circleParam 0 : Circle) = 1 := by
    simp [circleParam]
  have ha (t : I) : (circleParam t.val : Circle) = turnLoop 1 t := by
    simp [circleParam,AddCircle.toCircle_apply_mk,turnLoop]
  have hA : (fun t : I => (H t).im - (H 0).im) = angleLift p := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff _).mpr
    refine ⟨
      (Complex.continuous_im.comp (hH.comp continuous_subtype_val)).sub continuous_const,
      ?_,sub_self _⟩
    funext t
    change Circle.exp ((H t).im - (H 0).im) =
      phase (f (turnLoop 1 t)) (hn _) / phase (f 1) (hn _)
    rw [Circle.exp_sub,phase_of_log (hn _) ((he t).trans (congrArg f (ha t))),
      phase_of_log (hn _) ((he 0).trans (congrArg f hz))]
  have hw : winding p = n := by
    apply winding_eq_of_endpoint
    have hh : H 1 = H 0 + n * Ω := by simpa only [zero_add] using hn' 0
    rw [← hA]
    simp [hh,Complex.mul_im,Complex.mul_re]
  have hh : n = 1 := hw.symm.trans ht
  exact ⟨H,hH,he,fun t => by rw [hn',hh,Int.cast_one,one_mul]⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
