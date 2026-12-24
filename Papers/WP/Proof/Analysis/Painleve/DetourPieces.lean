import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
open Complex Set
namespace WP.Analysis.HuYanDetour

/-- An actual affine segment or circular arc, each parametrized on `[0,1]`. -/
inductive Piece where
  | line (p q : ℂ)
  | arc (center : ℂ) (radius leftAngle rightAngle : ℝ)

def Piece.eval : Piece → ℝ → ℂ
  | .line p q, t => p + t • (q - p)
  | .arc c r a b, t => circleMap c r (a + t * (b - a))

def Piece.cost : Piece → ℝ
  | .line p q => ‖q - p‖
  | .arc _ r a b => |r| * |b - a|

def Piece.velocity : Piece → ℝ → ℂ
  | .line p q, _ => q - p
  | .arc _ r a b, t => (b - a) • (circleMap 0 r (a + t * (b - a)) * Complex.I)

theorem Piece.cost_nonneg (p : Piece) : 0 ≤ p.cost := by
  cases p <;> simp only [cost] <;> positivity

theorem Piece.hasDerivAt (p : Piece) (t : ℝ) :
    HasDerivAt p.eval (p.velocity t) t := by
  cases p with
  | line p q =>
    change HasDerivAt (fun x : ℝ => p + x • (q - p)) (q - p) t
    simpa [Piece.eval, Piece.velocity] using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  | arc c r a b =>
    change HasDerivAt (fun x : ℝ => circleMap c r (a + x * (b - a)))
      ((b - a) • (circleMap 0 r (a + t * (b - a)) * Complex.I)) t
    simpa [eval, velocity, Function.comp_def] using
      (hasDerivAt_circleMap c r (a + t * (b - a))).scomp t
        (((hasDerivAt_id t).mul_const (b - a)).const_add a)

theorem Piece.contDiff (p : Piece) : ContDiff ℝ ⊤ p.eval := by
  cases p with
  | line p q => change ContDiff ℝ ⊤ (fun t : ℝ => p + t • (q - p)); fun_prop
  | arc c r a b =>
    exact (contDiff_circleMap c r).comp (contDiff_const.add (contDiff_id.mul contDiff_const))

theorem Piece.norm_velocity (p : Piece) (t : ℝ) : ‖p.velocity t‖ = p.cost := by
  cases p with
  | line p q => rfl
  | arc c r a b =>
    change ‖(b - a) • (circleMap 0 r (a + t * (b - a)) * Complex.I)‖ = |r| * |b - a|
    rw [norm_smul, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, Real.norm_eq_abs, mul_comm]

theorem Piece.norm_deriv (p : Piece) (t : ℝ) : ‖deriv p.eval t‖ = p.cost := by
  rw [(p.hasDerivAt t).deriv, p.norm_velocity]

@[simp] theorem line_zero (p q : ℂ) : (Piece.line p q).eval 0 = p := by simp [Piece.eval]
@[simp] theorem line_one (p q : ℂ) : (Piece.line p q).eval 1 = q := by simp [Piece.eval]
@[simp] theorem arc_zero (c : ℂ) (r a b : ℝ) :
    (Piece.arc c r a b).eval 0 = circleMap c r a := by simp [Piece.eval]
@[simp] theorem arc_one (c : ℂ) (r a b : ℝ) :
    (Piece.arc c r a b).eval 1 = circleMap c r b := by simp [Piece.eval]

theorem arc_mem_sphere (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (a b t : ℝ) :
    (Piece.arc c r a b).eval t ∈ Metric.sphere c r :=
  circleMap_mem_sphere c hr _

end WP.Analysis.HuYanDetour
