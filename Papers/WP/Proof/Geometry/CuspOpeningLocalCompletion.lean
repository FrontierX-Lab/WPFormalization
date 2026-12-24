import Papers.WP.Proof.Geometry.CuspOpeningInterpolation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.DenseOpeningLocal
open WP.V5.CuspOpening

/-- Exact full source wedge-width statement, constant BEFORE d/y and
including the continuous zero-height boundary and derivative clause. -/
theorem wedge_width_statement_proved :
    ∃ C : ℝ,0< C ∧ ∀d y : ℝ,0< d→0≤ y→ d*y≤1/4→
      wedgeWidth d y=(1-Real.sqrt (1-4*d^2*y^2))/(2*d) ∧
      d*y^2≤ wedgeWidth d y ∧ wedgeWidth d y≤2*d*y^2 ∧ |deriv (wedgeWidth d) y|≤ C*d*y := by
  refine ⟨4,by norm_num,?_⟩
  intro d y hd hy hsmall
  have hw:=wedgeWidth_bounds hd hy hsmall
  have hdw:=wedgeWidth_deriv_bounds hd hy hsmall
  refine ⟨rfl,hw.1,hw.2,?_⟩
  rw [abs_of_nonneg hdw.1]
  exact hdw.2

/-- Exact full source seam statement, including complex equality, actual
changed height, relative distortion and derivative with one absolute C. -/
theorem wedge_seam_statement_proved :
    ∃ C : ℝ,0< C ∧ ∀d y : ℝ,0< d→0< y→ d*y≤1/4→
      openingMobius d (-((wedgeWidth d y:ℝ):ℂ)+(y:ℂ)*Complex.I)=1+(seamHeight d y:ℂ)*Complex.I ∧
      seamHeight d y=y/(1-d*wedgeWidth d y) ∧
      1≤ seamHeight d y/y ∧ seamHeight d y/y≤1+C*d^2*y^2 ∧ |deriv (seamHeight d) y|≤ C := by
  refine ⟨4,by norm_num,?_⟩
  intro d y hd hy hsmall
  have hs:=seamHeight_bounds hd hy.le hsmall
  have hds:=seamHeight_deriv_bounds hd hy.le hsmall
  refine ⟨openingMobius_seam hd hy.le hsmall,rfl,?_,?_,?_⟩
  · exact (le_div_iff₀ hy).mpr (by simpa only [one_mul] using hs.1)
  · exact (div_le_iff₀ hy).mpr (by simpa only [mul_comm] using hs.2)
  · rw [abs_of_nonneg hds.1]
    exact hds.2

/-- The actual interpolation stays in [0,1] on its literal closed wedge,
from the original trace range. This is local coordinate data only. -/
theorem wedge_interpolation_range {d y x : ℝ} (hd : 0< d) (hy : 0< y)
    (hsmall : d*y≤1/4) (hx : -wedgeWidth d y≤ x ∧ x≤0)
    (trace : ℝ→ℝ) (hb : ∀t,0≤ trace t ∧ trace t≤1) :
    0≤ wedgeInterpolation d trace x y ∧ wedgeInterpolation d trace x y≤1 := by
  have hw:0< wedgeWidth d y:=(by positivity : (0:ℝ)< d*y^2).trans_le (wedgeWidth_bounds hd hy.le hsmall).1
  let theta:ℝ:=-x/wedgeWidth d y
  have ht0:0≤ theta:=div_nonneg (by linarith [hx.2]) hw.le
  have ht1:theta≤1:=(div_le_one hw).mpr (by linarith [hx.1])
  have he : wedgeInterpolation d trace x y=(1-theta)*trace y+theta*trace (seamHeight d y):=by
    unfold wedgeInterpolation theta
    ring
  rw [he]
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) (hb y).1) (mul_nonneg ht0 (hb _).1)
  · calc
      _≤(1-theta)*1+theta*1:=add_le_add
        (mul_le_mul_of_nonneg_left (hb y).2 (by linarith)) (mul_le_mul_of_nonneg_left (hb _).2 ht0)
      _=1:=by ring

/-- Literal hyperbolic coordinate gradient square y²[(∂x f)²+(∂y f)²]
is uniformly bounded by 64M² on the actual small wedge. No global
Lipschitz/H1 gluing or reconstructed BMZ surface is asserted. -/
theorem wedge_hyperbolic_gradient_squared_bound {d y x : ℝ} (hd : 0< d) (hy : 0< y)
    (hsmall : d*y≤1/4) (hx : -wedgeWidth d y≤ x ∧ x≤0)
    (trace : ℝ→ℝ) (M : NNReal) (htrace : LipschitzWith M (fun t=>trace (Real.exp t)))
    (ht : DifferentiableAt ℝ trace y) (hts : DifferentiableAt ℝ trace (seamHeight d y)) :
    y^2*wedgeGradientSquared d trace x y≤64*(M:ℝ)^2 := by
  have hgrad:=wedgeGradientSquared_bound hd hy hsmall hx trace M htrace ht hts
  have hs:(d*y)^2≤(1/4:ℝ)^2:=(sq_le_sq₀ (by positivity) (by norm_num)).mpr hsmall
  calc
    _≤ y^2*(49*(M:ℝ)^2*(d^2+1/y^2)):=mul_le_mul_of_nonneg_left hgrad (sq_nonneg y)
    _=49*(M:ℝ)^2*((d*y)^2+1):=by field_simp <;> ring
    _≤49*(M:ℝ)^2*((1/4:ℝ)^2+1):=mul_le_mul_of_nonneg_left (add_le_add hs (le_refl (1:ℝ))) (by positivity)
    _≤64*(M:ℝ)^2:=by nlinarith [sq_nonneg (M:ℝ)]

theorem wedge_hyperbolic_gradient_norm_bound {d y x : ℝ} (hd : 0< d) (hy : 0< y)
    (hsmall : d*y≤1/4) (hx : -wedgeWidth d y≤ x ∧ x≤0)
    (trace : ℝ→ℝ) (M : NNReal) (htrace : LipschitzWith M (fun t=>trace (Real.exp t)))
    (ht : DifferentiableAt ℝ trace y) (hts : DifferentiableAt ℝ trace (seamHeight d y)) :
    Real.sqrt (y^2*wedgeGradientSquared d trace x y)≤8*(M:ℝ) := by
  have hb:=wedge_hyperbolic_gradient_squared_bound hd hy hsmall hx trace M htrace ht hts
  have hn:0≤ y^2*wedgeGradientSquared d trace x y:=by unfold wedgeGradientSquared;positivity
  have hs:=Real.sq_sqrt hn
  nlinarith [Real.sqrt_nonneg (y^2*wedgeGradientSquared d trace x y),M.coe_nonneg]

#print axioms wedge_width_statement_proved
#print axioms wedge_seam_statement_proved
#print axioms wedge_interpolation_range
#print axioms wedge_hyperbolic_gradient_squared_bound
#print axioms wedge_hyperbolic_gradient_norm_bound
end WP.V5.DenseOpeningLocal
