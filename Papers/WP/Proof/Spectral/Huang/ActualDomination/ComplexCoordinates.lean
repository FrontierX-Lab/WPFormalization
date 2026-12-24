import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic

/-! OWN coordinate dictionary: the actual real Euclidean Laplacian on C is
exactly the two real second derivatives used in the source spectral interface.
All regularity orders here are finite or explicit C-infinity, never analytic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualDomination
open Complex

lemma deriv_real_line (z v:ℂ)(t:ℝ) : deriv (fun x:ℝ=>z+x • v) t=v := by
  have h:=((hasDerivAt_id t).smul_const v).const_add z
  simpa only [one_smul,id_eq] using h.deriv

lemma iteratedDeriv_real_line_two (z v:ℂ)(t:ℝ) :
    iteratedDeriv 2 (fun x:ℝ=>z+x • v) t=0 := by
  rw [show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one]
  have h:deriv (fun x:ℝ=>z+x • v)=(fun _=>v):=funext (deriv_real_line z v)
  rw [h,deriv_const]

lemma iteratedDeriv_comp_real_line_two (f:ℂ→ℂ)(z v:ℂ)(t:ℝ)
    (hf:ContDiffAt ℝ 2 f (z+t • v)) :
    iteratedDeriv 2 (fun x:ℝ=>f (z+x • v)) t=
      iteratedFDeriv ℝ 2 f (z+t • v) (fun _=>v) := by
  have h:=iteratedDeriv_vcomp_two (f := fun x:ℝ=>z+x • v) (g := f) (x := t) hf
    (show ContDiffAt ℝ 2 (fun x:ℝ=>z+x • v) t by fun_prop)
  simpa only [Function.comp_def,deriv_real_line,iteratedDeriv_real_line_two,
    map_zero,add_zero] using h

/-- Exact complex-vs-real-two-partial normalization, including both directions
and no change of the physical upstairs point. -/
theorem laplacian_eq_real_partials (f:ℂ→ℂ)(x y:ℝ)
    (hf:ContDiffAt ℝ 2 f ((x:ℂ)+(y:ℂ)*I)) :
    Laplacian.laplacian f ((x:ℂ)+(y:ℂ)*I)=
      iteratedDeriv 2 (fun t:ℝ=>f ((t:ℂ)+(y:ℂ)*I)) x+
      iteratedDeriv 2 (fun t:ℝ=>f ((x:ℂ)+(t:ℂ)*I)) y := by
  have hx:ContDiffAt ℝ 2 f ((y:ℂ)*I+x • (1:ℂ)):=by
    simpa only [real_smul,ofReal_mul,mul_one,add_comm] using hf
  have hy:ContDiffAt ℝ 2 f ((x:ℂ)+y • I):=by
    simpa only [real_smul] using hf
  have h1:=iteratedDeriv_comp_real_line_two f ((y:ℂ)*I) 1 x hx
  have h2:=iteratedDeriv_comp_real_line_two f (x:ℂ) I y hy
  simp only [real_smul,mul_one] at h1 h2
  have hv1:(fun _:Fin 2=>(1:ℂ))=![1,1]:=by ext i;fin_cases i <;> rfl
  have hv2:(fun _:Fin 2=>I)=![I,I]:=by ext i;fin_cases i <;> rfl
  rw [hv1] at h1
  have h1' : iteratedDeriv 2 (fun t:ℝ=>f ((t:ℂ)+(y:ℂ)*I)) x =
      iteratedFDeriv ℝ 2 f ((x:ℂ)+(y:ℂ)*I) ![1,1] := by
    simpa only [add_comm ((y:ℂ)*I)] using h1
  rw [hv2] at h2
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  exact congrArg₂ (fun a b:ℂ=>a+b) h1'.symm h2.symm

end WP.V5.Spectral.ActualDomination
