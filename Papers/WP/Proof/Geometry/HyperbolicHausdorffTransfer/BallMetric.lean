import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Metric UpperHalfPlane
open scoped NNReal
namespace WP.V5.Stage1.HyperbolicH1

/-- Elementary exponential bound, valid without an upper bound on t. -/
theorem exp_sub_one_le_mul_exp (t:ℝ):Real.exp t-1≤t*Real.exp t:=by
  have h:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  have he:Real.exp t*Real.exp (-t)=1:=by rw [←Real.exp_add];simp
  rw [he] at h
  nlinarith

/-- True height distortion in a hyperbolic ball. -/
theorem ball_height_bounds (p z:ℍ) (r:ℝ) (hz:z∈ball p r):
    p.im/Real.exp r≤z.im ∧ z.im≤p.im*Real.exp r:=by
  have hd:dist z p≤r:=le_of_lt hz
  have h:=im_le_im_mul_exp_dist z p
  have hi:=im_div_exp_dist_le p z
  constructor
  · apply le_trans _ hi
    apply div_le_div_of_nonneg_left p.im_pos.le (Real.exp_pos _) (Real.exp_le_exp.mpr _)
    simpa only [dist_comm] using hd
  · exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) p.im_pos.le)

/-- The coordinate map is Lipschitz on the actual hyp-ball with a factor
asymptotic to the height p.im. This is a metric proof, not a homeomorphism
silently promoted to an isometry. -/
theorem coe_lipschitzOn_ball (p:ℍ) (r:ℝ):
    LipschitzOnWith ⟨p.im*Real.exp (3*r),by positivity⟩
      (fun z:ℍ=>(z:ℂ)) (ball p r):=by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  have hzp:dist z p<r:=hz
  have hpw:dist p w<r:=by simpa only [dist_comm] using (show dist w p<r from hw)
  have hd:dist z w≤2*r:=by linarith [dist_triangle z p w]
  have hy:= (ball_height_bounds p w r hw).2
  calc
    dist (z:ℂ) (w:ℂ)≤w.im*(Real.exp (dist z w)-1):=dist_coe_le z w
    _≤w.im*(dist z w*Real.exp (dist z w)):=mul_le_mul_of_nonneg_left
      (exp_sub_one_le_mul_exp _) w.im_pos.le
    _≤(p.im*Real.exp r)*(dist z w*Real.exp (2*r)):=by gcongr
    _=(p.im*Real.exp (3*r))*dist z w:=by
      rw [show 3*r=r+2*r by ring,Real.exp_add]
      ring

/-- The inverse metric comparison on the SAME ball; the factor tends
to 1/p.im. No compactness or global face isometry is presumed. -/
theorem hyp_dist_le_coe_on_ball (p:ℍ) (r:ℝ) (z w:ℍ)
    (hz:z∈ball p r) (hw:w∈ball p r):
    dist z w≤(Real.exp r/p.im)*dist (z:ℂ) (w:ℂ):=by
  have ha:= (ball_height_bounds p z r hz).1
  have hb:= (ball_height_bounds p w r hw).1
  have hpos:0<p.im/Real.exp r:=by positivity
  have hs:p.im/Real.exp r≤Real.sqrt (z.im*w.im):=by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul ha hb (by positivity) z.im_pos.le]
  calc
    dist z w≤dist (z:ℂ) (w:ℂ)/Real.sqrt (z.im*w.im):=dist_le_dist_coe_div_sqrt z w
    _≤dist (z:ℂ) (w:ℂ)/(p.im/Real.exp r):=
      div_le_div_of_nonneg_left dist_nonneg hpos hs
    _=(Real.exp r/p.im)*dist (z:ℂ) (w:ℂ):=by field_simp

end WP.V5.Stage1.HyperbolicH1
