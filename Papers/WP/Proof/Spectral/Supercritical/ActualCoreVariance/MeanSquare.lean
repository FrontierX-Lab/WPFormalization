import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average

/-! Exact complex Bochner-mean mass decomposition for every finite measure,
including measure zero. No variance identity is supplied as a result field. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.Stage1.ActualCoreVariance

theorem complex_mean_square_decomposition {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsFiniteMeasure mu] (u : X→ℂ) (hu : MemLp u 2 mu) :
    (∫x,‖u x‖^2∂mu)=mu.real univ*‖(⨍y,u y∂mu)‖^2+
      ∫x,‖u x-(⨍y,u y∂mu)‖^2∂mu := by
  let m:=⨍y,u y∂mu
  have hv : MemLp (fun x=>u x-m) 2 mu:=hu.sub (memLp_const m)
  have hvI : Integrable (fun x=>u x-m) mu:=hv.integrable (by norm_num)
  have hvSq : Integrable (fun x=>‖u x-m‖^2) mu:=hv.norm.integrable_sq
  have hcross : Integrable (fun x=>2*inner ℝ m (u x-m)) mu:=
    (hvI.const_inner m).const_mul 2
  have hsum : Integrable (fun x=>‖u x-m‖^2+2*inner ℝ m (u x-m)) mu:=hvSq.add hcross
  have hpoint (x : X) : ‖u x‖^2=(‖u x-m‖^2+2*inner ℝ m (u x-m))+‖m‖^2 := by
    calc
      _=‖(u x-m)+m‖^2 := by rw [sub_add_cancel]
      _=_ := by rw [norm_add_sq_real,real_inner_comm (u x-m) m]
  simp_rw [hpoint]
  rw [integral_add hsum (integrable_const _),integral_add hvSq hcross,
    integral_const_mul,integral_inner hvI m,integral_sub_average,
    inner_zero_right,mul_zero,add_zero,integral_const,smul_eq_mul]
  ring

end WP.V5.Stage1.ActualCoreVariance
