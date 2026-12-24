import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic

/-! A holomorphic scalar of unit modulus on the boundary and norm at most
one on the closed right half-plane has nonpositive normal log derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

/-- The inward derivative of the original log modulus has the sign forced
by contractivity. The ordinary derivative is used at the exact boundary. -/
theorem nonpositive_logarithmic_derivative_of_right_contractive
    (f : ℂ→ℂ) (z : ℂ) (hz : z.re=0) (h : DifferentiableAt ℂ f z)
    (hUnit : ‖f z‖=1) (hBound : ∀ w : ℂ, 0≤w.re → ‖f w‖≤1) :
    (deriv f z/f z).re≤0 := by
  let v (t : ℝ) := f (z+(t:ℂ))
  let a (t : ℝ) := (v t).re
  let b (t : ℝ) := (v t).im
  let H (t : ℝ) := (a t)^2+(b t)^2
  have hs : HasDerivAt (fun t : ℝ => z+(t:ℂ)) (1:ℂ) 0 :=
    ((Complex.ofRealCLM.hasFDerivAt).hasDerivAt.const_add z)
  have hv : HasDerivAt v (deriv f z) 0 := by
    have hf : HasDerivAt f (deriv f z) (z+((0:ℝ):ℂ)) := by
      simpa only [Complex.ofReal_zero, add_zero] using h.hasDerivAt
    have hh := hf.scomp (0:ℝ) hs
    change HasDerivAt (fun t : ℝ => f (z+(t:ℂ))) ((1:ℂ) • (deriv f z)) 0 at hh
    simpa only [one_smul] using hh
  have ha : HasDerivAt a (deriv f z).re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hv
  have hb : HasDerivAt b (deriv f z).im 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hv
  have hD : HasDerivAt H (2*(deriv f z/f z).re) 0 := by
    have hd := (ha.pow 2).add (hb.pow 2)
    convert hd using 1
    rw [div_eq_mul_inv,Complex.inv_eq_conj hUnit,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    simp [a,b,v]
    ring
  have hH (t : ℝ) : H t=‖v t‖^2 := by
    dsimp only [H,a,b]
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  have hH0 : H 0=1 := by rw [hH]; simp [v,hUnit]
  have hRight : Tendsto (fun t : ℝ => t⁻¹ • (H t-H 0)) (𝓝[>] (0:ℝ))
      (𝓝 (2*(deriv f z/f z).re)) := by simpa only [zero_add] using hD.tendsto_slope_zero_right
  have hNeg : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t⁻¹ • (H t-H 0)≤0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hT : 0<t := ht
    have hb : ‖v t‖≤1 := hBound _ (by simpa [Complex.add_re,hz] using hT.le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [one_pow] at hsq
    rw [hH t,hH0,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hT.le) (sub_nonpos.mpr hsq)
  have hS := le_of_tendsto hRight hNeg
  linarith

#print axioms nonpositive_logarithmic_derivative_of_right_contractive

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
