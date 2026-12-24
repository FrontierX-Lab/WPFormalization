import Papers.WP.Proof.Analysis.Painleve.CCH.NativeWeierstrassFamily

/-! An explicit counterclockwise circle based at -4. This is an independent
cycle candidate, not the nonconvex original C of Costin--Costin--Huang Note9. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter PainleveNativeElliptic
open scoped Topology

def circlePhase (z : ℂ) : ℂ := exp ((2 * (Real.pi : ℂ) * I) * z)

def circleCoordinate (z : ℂ) : ℂ := -2 - 2 * circlePhase z

def circleVelocity (z : ℂ) : ℂ := -4 * (Real.pi : ℂ) * I * circlePhase z

lemma circlePhase_ne_zero (z : ℂ) : circlePhase z ≠ 0 := exp_ne_zero _

lemma circlePhase_real_norm (t : ℝ) : ‖circlePhase (t : ℂ)‖ = 1 := by
  rw [circlePhase, Complex.norm_exp]
  simp

lemma circlePhase_zero : circlePhase 0 = 1 := by simp [circlePhase]

lemma circlePhase_periodic (z : ℂ) : circlePhase (z + 1) = circlePhase z := by
  unfold circlePhase
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma circleCoordinate_periodic (z : ℂ) : circleCoordinate (z + 1) = circleCoordinate z := by
  simp only [circleCoordinate, circlePhase_periodic]

lemma circleCoordinate_zero : circleCoordinate 0 = -4 := by norm_num [circleCoordinate, circlePhase]

lemma circleCoordinate_one : circleCoordinate 1 = -4 := by
  simpa only [zero_add, circleCoordinate_zero] using circleCoordinate_periodic 0

lemma circlePhase_hasDerivAt (z : ℂ) :
    HasDerivAt circlePhase ((2 * (Real.pi : ℂ) * I) * circlePhase z) z := by
  have hh := ((hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * I)).cexp
  convert hh using 1
  · rfl
  · dsimp only [circlePhase, id_eq]
    ring

lemma circleCoordinate_hasDerivAt (z : ℂ) :
    HasDerivAt circleCoordinate (circleVelocity z) z := by
  have hh := (hasDerivAt_const z (-2 : ℂ)).sub ((circlePhase_hasDerivAt z).const_mul 2)
  convert hh using 1
  · rfl
  · dsimp only [circleVelocity]
    ring

lemma circlePhase_analytic (z : ℂ) : AnalyticAt ℂ circlePhase z := by
  unfold circlePhase
  fun_prop

lemma circleCoordinate_analytic (z : ℂ) : AnalyticAt ℂ circleCoordinate z := by
  unfold circleCoordinate
  exact analyticAt_const.sub (analyticAt_const.mul (circlePhase_analytic z))

lemma circleCoordinate_real_circle (t : ℝ) : ‖circleCoordinate (t : ℂ) + 2‖ = 2 := by
  have he : circleCoordinate (t : ℂ) + 2 = -2 * circlePhase (t : ℂ) := by
    unfold circleCoordinate
    ring
  rw [he, norm_mul, circlePhase_real_norm]
  norm_num

/-- Algebraic circle constraint in native coordinates, used in the root-free estimate. -/
lemma circle_norm_relation {u : ℂ} (hu : ‖u + 2‖ = 2) :
    ‖u‖ ^ 2 = -4 * u.re := by
  have hh := congrArg (fun x : ℝ => x ^ 2) hu
  norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im] at hh ⊢
  nlinarith

end WP.Analysis.PainleveNativeCircle
