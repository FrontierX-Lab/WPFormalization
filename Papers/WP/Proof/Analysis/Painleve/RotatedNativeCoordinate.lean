import Papers.WP.Proof.Analysis.Painleve.NativeCoordinate

noncomputable section
namespace WP.Analysis.PainleveRotatedNative
open Complex Filter
open scoped Topology
abbrev action : ℝ := PainleveNativeActual.action
lemma action_pos : 0<action := PainleveNativeActual.action_pos
lemma action_sq : action^2=(192/25:ℝ) := PainleveNativeActual.action_sq

/-- A genuine logarithm branch centered at the angle encoded by `-b.im`.
The native and PI normalizations remain exactly unchanged. -/
def fifthRoot (b x : ℂ) : ℂ := Complex.exp ((Complex.log (Complex.exp b*x/(action:ℂ))-b)/5)
def coordinate (b x : ℂ) : ℂ := fifthRoot b x^4

variable {b : ℂ}

lemma fifthRoot_ne_zero (x : ℂ) : fifthRoot b x≠0 := Complex.exp_ne_zero _

lemma fifthRoot_pow_five (x : ℂ) (hx : x≠0) : fifthRoot b x^5=x/(action:ℂ) := by
  unfold fifthRoot
  rw [←Complex.exp_nat_mul]
  norm_num
  rw [show (5:ℂ)*((Complex.log (Complex.exp b*x/(action:ℂ))-b)/5)=
    Complex.log (Complex.exp b*x/(action:ℂ))-b by ring]
  rw [Complex.exp_sub,Complex.exp_log (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero b) hx)
    (Complex.ofReal_ne_zero.mpr action_pos.ne'))]
  field_simp [Complex.exp_ne_zero b]

lemma fifthRoot_pow_ten (x : ℂ) (hx : x≠0) : fifthRoot b x^10=(25/192:ℂ)*x^2 := by
  have ha : (action:ℂ)^2=(192/25:ℂ) := by
    rw [←Complex.ofReal_pow,action_sq]
    norm_num
  calc
    _ = (fifthRoot b x^5)^2 := by ring
    _ = (x/(action:ℂ))^2 := by rw [fifthRoot_pow_five x hx]
    _ = _ := by rw [div_pow,ha]; ring

lemma fifthRoot_hasDerivAt (x : ℂ) (hx0 : x≠0)
    (hx : Complex.exp b*x/(action:ℂ)∈Complex.slitPlane) :
    HasDerivAt (fifthRoot b) (fifthRoot b x/(5*x)) x := by
  have ha0 : (action:ℂ)≠0 := Complex.ofReal_ne_zero.mpr action_pos.ne'
  have hd := (((((hasDerivAt_id x).const_mul (Complex.exp b)).div_const (action:ℂ)).clog hx).sub_const b).div_const (5:ℂ) |>.cexp
  convert hd using 1
  · funext z
    rfl
  · dsimp [fifthRoot]
    field_simp [ha0,hx0,Complex.exp_ne_zero b]

lemma fifthRoot_analyticAt (x : ℂ) (hx : Complex.exp b*x/(action:ℂ)∈Complex.slitPlane) :
    AnalyticAt ℂ (fifthRoot b) x :=
  (((((analyticAt_const.mul analyticAt_id).div_const (c := (action:ℂ))).clog hx).sub analyticAt_const).div_const (c := (5:ℂ))).cexp

lemma coordinate_hasDerivAt (x : ℂ) (hx0 : x≠0)
    (hx : Complex.exp b*x/(action:ℂ)∈Complex.slitPlane) :
    HasDerivAt (coordinate b) (4*fifthRoot b x^4/(5*x)) x := by
  apply (fifthRoot_hasDerivAt x hx0 hx |>.pow 4).congr_deriv
  field_simp [hx0]
  ring

lemma coordinate_analyticAt (x : ℂ) (hx : Complex.exp b*x/(action:ℂ)∈Complex.slitPlane) :
    AnalyticAt ℂ (coordinate b) x := (fifthRoot_analyticAt x hx).pow 4

lemma coordinate_deriv_ne_zero (x : ℂ) (hx0 : x≠0)
    (hx : Complex.exp b*x/(action:ℂ)∈Complex.slitPlane) : deriv (coordinate b) x≠0 := by
  rw [(coordinate_hasDerivAt x hx0 hx).deriv]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 (fifthRoot_ne_zero x)))
    (mul_ne_zero (by norm_num) hx0)

end WP.Analysis.PainleveRotatedNative
