import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianTransport

/-! Conformal germs preserve the winding of every sufficiently small loop about their centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

theorem turn_regular {g : ℂ → ℂ} {a p : ℂ}
    (h : HasDerivAt g a p) (ha : a ≠ 0) (hd : ∀ᶠ z in 𝓝 p, ContinuousAt g z) :
    ∃ U ∈ 𝓝 p, ∀ (f : Circle → ℂ) (hf : Continuous f) (hn : ∀ z, f z ≠ p),
      (∀ z, f z ∈ U) → ∃ (hc : Continuous (fun z => g (f z)))
        (he : ∀ z, g (f z) ≠ g p),
      turn (fun z => g (f z) - g p) (hc.sub continuous_const)
        (fun z => sub_ne_zero.mpr (he z)) =
      turn (fun z => f z - p) (hf.sub continuous_const) (fun z => sub_ne_zero.mpr (hn z)) := by
  let U : Set ℂ := {z | ContinuousAt g z ∧
    ‖g z - g p - (z - p) * a‖ ≤ ‖a‖ / 2 * ‖z-p‖}
  have hU : U ∈ 𝓝 p := hd.and (h.isLittleO.def (half_pos (norm_pos_iff.mpr ha)))
  refine ⟨U,hU,?_⟩
  intro f hf hn hu
  have hm (z : Circle) : ‖g (f z) - g p - (f z - p) * a‖ < ‖(f z - p) * a‖ := by
    rw [norm_mul,mul_comm ‖_ - _‖ ‖a‖]
    exact lt_of_le_of_lt (hu z).2 (mul_lt_mul_of_pos_right
      (half_lt_self (norm_pos_iff.mpr ha)) (norm_pos_iff.mpr (sub_ne_zero.mpr (hn z))))
  have he (z : Circle) : g (f z) ≠ g p := by
    intro hz
    have ht := hm z
    rw [hz,sub_self,zero_sub,norm_neg] at ht
    exact ht.false
  have hc := continuous_iff_continuousAt.mpr
    (fun z => (show ContinuousAt g (f z) from (hu z).1).comp hf.continuousAt)
  refine ⟨hc,he,?_⟩
  symm
  rw [← turn_scale _ _ ha]
  exact turn_near hm

theorem turn_value {f : Circle → ℂ} {hf : Continuous f} {hn : ∀ z, f z ≠ 0}
    {p : ℂ} {hp : ∀ z, f z ≠ p} (h : p = 0) :
    turn (fun z => f z - p) (hf.sub continuous_const) (fun z => sub_ne_zero.mpr (hp z)) =
    turn f hf hn := by
  subst p
  simp

theorem turn_radius {r : ℝ} (hr : 0 < r) :
    turn (fun z : Circle => (z : ℂ) * r) (continuous_subtype_val.mul continuous_const)
      (fun z => mul_ne_zero z.coe_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')) = 1 :=
  (turn_scale _ _ (Complex.ofReal_ne_zero.mpr hr.ne')).trans turn_id

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
