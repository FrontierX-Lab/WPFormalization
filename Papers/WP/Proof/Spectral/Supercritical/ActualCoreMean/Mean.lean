import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
set_option autoImplicit false
universe u
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Stage1.ActualCoreMean

variable {X : Type u} [MeasurableSpace X] (mu : Measure X) [IsFiniteMeasure mu]

/-- The actual Bochner average is complex-linear on equivalence classes in L2. -/
def meanLinearMap : Lp ℂ 2 mu →ₗ[ℂ] ℂ where
  toFun u := ⨍ x,u x ∂mu
  map_add' u v := by
    calc
      (⨍ x,(u+v) x ∂mu)=(⨍ x,u x+v x ∂mu) := average_congr (Lp.coeFn_add u v)
      _=(⨍ x,u x ∂mu)+(⨍ x,v x ∂mu) :=
        average_add ((Lp.memLp u).integrable (by norm_num)) ((Lp.memLp v).integrable (by norm_num))
  map_smul' c u := by
    calc
      (⨍ x,(c • u) x ∂mu)=(⨍ x,c • u x ∂mu) := average_congr (Lp.coeFn_smul c u)
      _=c • (⨍ x,u x ∂mu) := average_const_smul mu c _

/-- Jensen's exact physical mass coefficient, also for a zero finite measure. -/
theorem mean_mass_jensen (u : X → ℂ) (hu : MemLp u 2 mu) :
    mu.real univ * ‖(⨍ x,u x ∂mu)‖^2 ≤ ∫ x,‖u x‖^2 ∂mu := by
  let m:=⨍ x,u x ∂mu
  have hv : MemLp (fun x=>u x-m) 2 mu:=hu.sub (memLp_const m)
  have hvI : Integrable (fun x=>u x-m) mu:=hv.integrable (by norm_num)
  have hvSq : Integrable (fun x=>‖u x-m‖^2) mu:=hv.norm.integrable_sq
  have hcross : Integrable (fun x=>2*inner ℝ m (u x-m)) mu:=(hvI.const_inner m).const_mul 2
  have hpoint (x : X) : ‖u x‖^2=
      (‖u x-m‖^2+2*inner ℝ m (u x-m))+‖m‖^2 := by
    calc
      ‖u x‖^2=‖(u x-m)+m‖^2 := by congr 1;abel
      _=_ := by rw [norm_add_sq_real,real_inner_comm (u x-m) m]
  have hsum : Integrable (fun x=>‖u x-m‖^2+2*inner ℝ m (u x-m)) mu:=hvSq.add hcross
  have hid : (∫ x,‖u x‖^2 ∂mu)=
      (∫ x,‖u x-m‖^2 ∂mu)+mu.real univ*‖m‖^2 := by
    simp_rw [hpoint]
    rw [integral_add hsum (integrable_const _),integral_add hvSq hcross,
      integral_const_mul,integral_inner hvI m,integral_sub_average,inner_zero_right,
      mul_zero,add_zero,integral_const,smul_eq_mul]
  change mu.real univ*‖m‖^2≤_
  rw [hid]
  exact le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _)

end WP.V5.Stage1.ActualCoreMean
