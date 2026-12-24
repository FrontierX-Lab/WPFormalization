import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section
namespace WP.Analysis.PainleveNativeActual
open Complex Filter
open scoped Topology

/-- The exact original PI/native normalization, independent of any existence
package or asymptotic interface. -/
def action : ℝ := 8*Real.sqrt 3/5

theorem action_pos : 0<action := by unfold action; positivity

theorem action_sq : action^2=(192/25 : ℝ) := by
  unfold action
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ)≤3)
  nlinarith

def fifthRoot (x : ℂ) : ℂ := Complex.exp (Complex.log (x/(action : ℂ))/5)
def coordinate (x : ℂ) : ℂ := fifthRoot x^4

theorem fifthRoot_ne_zero (x : ℂ) : fifthRoot x≠0 := Complex.exp_ne_zero _

theorem fifthRoot_pow_five (x : ℂ) (hx : x≠0) : fifthRoot x^5=x/(action : ℂ) := by
  unfold fifthRoot
  rw [←Complex.exp_nat_mul]
  norm_num
  rw [show (5 : ℂ)*(Complex.log (x/(action : ℂ))/5)=Complex.log (x/(action : ℂ)) by ring,
    Complex.exp_log (div_ne_zero hx (Complex.ofReal_ne_zero.mpr action_pos.ne'))]

theorem fifthRoot_pow_ten (x : ℂ) (hx : x≠0) : fifthRoot x^10=(25/192 : ℂ)*x^2 := by
  have ha : (action : ℂ)^2=(192/25 : ℂ) := by
    rw [←Complex.ofReal_pow,action_sq]
    norm_num
  calc
    _ = (fifthRoot x^5)^2 := by ring
    _ = (x/(action : ℂ))^2 := by rw [fifthRoot_pow_five x hx]
    _ = _ := by rw [div_pow,ha]; ring

theorem fifthRoot_hasDerivAt (x : ℂ) (hx0 : x≠0)
    (hx : x/(action : ℂ)∈Complex.slitPlane) :
    HasDerivAt fifthRoot (fifthRoot x/(5*x)) x := by
  have ha0 : (action : ℂ)≠0 := Complex.ofReal_ne_zero.mpr action_pos.ne'
  have hd := (((hasDerivAt_id x).div_const (action : ℂ)).clog hx).div_const (5 : ℂ) |>.cexp
  convert hd using 1
  · funext z
    rfl
  · dsimp [fifthRoot]
    field_simp [ha0,hx0]

theorem fifthRoot_analyticAt (x : ℂ) (hx : x/(action : ℂ)∈Complex.slitPlane) :
    AnalyticAt ℂ fifthRoot x :=
  (((analyticAt_id.div_const (c := (action : ℂ))).clog hx).div_const (c := (5 : ℂ))).cexp

theorem coordinate_hasDerivAt (x : ℂ) (hx0 : x≠0)
    (hx : x/(action : ℂ)∈Complex.slitPlane) :
    HasDerivAt coordinate (4*fifthRoot x^4/(5*x)) x := by
  apply (fifthRoot_hasDerivAt x hx0 hx |>.pow 4).congr_deriv
  field_simp [hx0]
  ring

theorem coordinate_analyticAt (x : ℂ) (hx : x/(action : ℂ)∈Complex.slitPlane) :
    AnalyticAt ℂ coordinate x := (fifthRoot_analyticAt x hx).pow 4

theorem coordinate_deriv_ne_zero (x : ℂ) (hx0 : x≠0)
    (hx : x/(action : ℂ)∈Complex.slitPlane) : deriv coordinate x≠0 := by
  rw [(coordinate_hasDerivAt x hx0 hx).deriv]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 (fifthRoot_ne_zero x)))
    (mul_ne_zero (by norm_num) hx0)

end WP.Analysis.PainleveNativeActual
