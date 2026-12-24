import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Elementary uniqueness of the real harmonic-oscillator Cauchy problem,
proved by the constant nonnegative energy. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic

lemma real_oscillator_solution (f g:ℝ→ℝ) (c:ℝ) (hc:c≠0)
    (hf:∀t:ℝ,HasDerivAt f (g t) t)
    (hg:∀t:ℝ,HasDerivAt g (-c^2*f t) t)
    (hf0:f 0=0) (hg0:g 0=1) (t:ℝ) :
    f t=Real.sin (c*t)/c ∧ g t=Real.cos (c*t) := by
  let u:ℝ→ℝ:=fun x=>f x-Real.sin (c*x)/c
  let v:ℝ→ℝ:=fun x=>g x-Real.cos (c*x)
  have hu (x:ℝ):HasDerivAt u (v x) x := by
    have hd:=((Real.hasDerivAt_sin (c*x)).comp x ((hasDerivAt_id x).const_mul c)).div_const c
    convert (hf x).sub hd using 1
    · rfl
    · dsimp only [v,id_eq]
      field_simp
  have hv (x:ℝ):HasDerivAt v (-c^2*u x) x := by
    have hd:=(Real.hasDerivAt_cos (c*x)).comp x ((hasDerivAt_id x).const_mul c)
    convert (hg x).sub hd using 1
    · rfl
    · dsimp only [u,id_eq]
      field_simp
      ring
  let E:ℝ→ℝ:=fun x=>(v x)^2+c^2*(u x)^2
  have hE (x:ℝ):HasDerivAt E 0 x := by
    convert ((hv x).pow 2).add (((hu x).pow 2).const_mul (c^2)) using 1
    ring
  have he:=is_const_of_deriv_eq_zero (fun x=>(hE x).differentiableAt)
    (fun x=>(hE x).deriv) t 0
  have he0:E 0=0:=by simp [E,u,v,hf0,hg0]
  rw [he0] at he
  dsimp only [E] at he
  have hcu:(c*u t)^2=0 := by nlinarith [sq_nonneg (v t)]
  have hut:u t=0 := by
    have hm:=mul_self_eq_zero.mp (by simpa only [pow_two] using hcu)
    exact (mul_eq_zero.mp hm).resolve_left hc
  have hvt:v t=0:=by rw [hut] at he; nlinarith [sq_nonneg (v t)]
  exact ⟨sub_eq_zero.mp hut,sub_eq_zero.mp hvt⟩

end WP.V5.Brownian.StationaryAnalytic
