import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic

noncomputable section
open Set Complex
open scoped Real Topology

namespace WP.V5.Local.ConformalWitness.CuspPuncturedDisk

/-- The genuine analytic exponential coordinate retains EVERY integer
translate by the actual real period, including negative translates. -/
theorem qParam_add_int_period (h : ℝ) (hh : h ≠ 0) (z : ℂ) (m : ℤ) :
    Function.Periodic.qParam h (z + (m : ℂ) * (h : ℂ)) =
      Function.Periodic.qParam h z := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have he : 2 * (Real.pi : ℂ) * I * (z + (m : ℂ) * h) / h =
      2 * Real.pi * I * z / h + (m : ℂ) * (2 * Real.pi * I) := by
    field_simp
  rw [Function.Periodic.qParam, he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]
  rfl

/-- WHOLE fibres, not merely periodicity of the coordinate. -/
theorem qParam_eq_iff_int_period (h : ℝ) (hh : h ≠ 0) (z w : ℂ) :
    Function.Periodic.qParam h z = Function.Periodic.qParam h w ↔
      ∃ m : ℤ, w = z + (m : ℂ) * (h : ℂ) := by
  constructor
  · intro he
    obtain ⟨m, hm⟩ := Function.Periodic.qParam_left_inv_mod_period hh z
    obtain ⟨n, hn⟩ := Function.Periodic.qParam_left_inv_mod_period hh w
    have hsum : z + (m : ℂ) * h = w + (n : ℂ) * h :=
      hm.symm.trans ((congrArg (Function.Periodic.invQParam h) he).trans hn)
    refine ⟨m - n, ?_⟩
    calc
      w = (w + (n : ℂ) * h) - (n : ℂ) * h := by ring
      _ = (z + (m : ℂ) * h) - (n : ℂ) * h := by rw [hsum]
      _ = z + ((m - n : ℤ) : ℂ) * h := by push_cast; ring
  · rintro ⟨m, rfl⟩
    exact (qParam_add_int_period h hh z m).symm

/-- Every point of the actual punctured disk is supplied by a point of
the specified strict upper half-plane, and every original point is retained. -/
theorem qParam_image_halfPlane (h : ℝ) (hh : 0 < h) (Y : ℝ) :
    Function.Periodic.qParam h '' {z : ℂ | Y < z.im} =
      {w : ℂ | w ≠ 0 ∧ ‖w‖ < Real.exp (-2 * Real.pi * Y / h)} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Function.Periodic.qParam_ne_zero z,
      (Function.Periodic.norm_qParam_lt_iff hh Y z).mpr hz⟩
  · rintro ⟨hw0, hw⟩
    refine ⟨Function.Periodic.invQParam h w, ?_,
      Function.Periodic.qParam_right_inv hh.ne' hw0⟩
    apply (Function.Periodic.norm_qParam_lt_iff hh Y _).mp
    rwa [Function.Periodic.qParam_right_inv hh.ne' hw0]

/-- The actual exponential coordinate is open; no inverse continuity is
assumed for the future descended quotient map. -/
theorem isOpenMap_qParam (h : ℝ) (hh : h ≠ 0) :
    IsOpenMap (Function.Periodic.qParam h) := by
  let c : ℂ := 2 * Real.pi * I / h
  have hc : c ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hh)
  have ho := Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ c hc).isOpenMap
  have he : Complex.exp ∘ (Homeomorph.mulLeft₀ c hc) = Function.Periodic.qParam h := by
    funext z
    change Complex.exp (c * z) = Complex.exp (2 * Real.pi * I * z / h)
    congr 1
    dsimp [c]
    ring
  exact he ▸ ho

end WP.V5.Local.ConformalWitness.CuspPuncturedDisk
