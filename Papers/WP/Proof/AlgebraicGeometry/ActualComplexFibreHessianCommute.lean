import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreCompactCoefficients

/-! The normalized complex Hessian commutes with projection along a complex line.
All coefficients on the product have compact support; no boundary terms remain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Two (E : Type) := E → E → E → ℝ
abbrev Three (E : Type) := E → E → E → E → ℝ

def conjugate (J : E → E) (A : Two E) (u v w : E) (p : E) : ℝ :=
  (4 * π)⁻¹ * (dir (J u) (A (J v) (J w)) -
    dir (J v) (A (J u) (J w)) + dir (J w) (A (J u) (J v))) p

def differential (B : Three E) (u v a b : E) : E → ℝ :=
  dir u (B v a b) - dir v (B u a b) + dir a (B u v b) - dir b (B u v a)

def hessian (J : E → E) (f : E → ℝ) (u v x : E) :=
  (4 * π)⁻¹ * (dir u (dir (J v) f) x - dir v (dir (J u) f) x)

theorem conjugate_test (J : E → E) {A : Two E} (h : ∀ a b, Test (A a b))
    (u v w : E) : Test (conjugate J A u v w) :=
  ((((h _ _).partialD _).sub ((h _ _).partialD _)).add ((h _ _).partialD _)).scale _

def hor (u : E) := (u, (0 : ℂ))
def ver (E : Type) [Zero E] (z : ℂ) := ((0 : E), z)
def product (J : E → E) (p : E × ℂ) := (J p.1, Complex.I * p.2)

variable (J : E → E) (hJ : J 0 = 0)
    {A : Two (E × ℂ)} (h : ∀ a b, Test (A a b))

local notation "a" => ver E 1
local notation "b" => ver E Complex.I

include hJ h in
theorem push_conjugate
    (hinv : A (product J a) (product J b) = A a b) (u : E) :
    push (conjugate (product J) A (hor u) a b) =
      fun x => (4 * π)⁻¹ * dir (J u) (push (A a b)) x := by
  have hu : product J (hor u) = hor (J u) := by simp [product, hor]
  have ha : product J a = ver E (Complex.I * 1) := Prod.ext hJ rfl
  have hb : product J b = ver E (Complex.I * Complex.I) := Prod.ext hJ rfl
  funext x
  unfold conjugate
  rw [hinv, hu, ha, hb, push, integral_const_mul]
  congr 1
  refine (push_add x (((h _ _).partialD _).sub ((h _ _).partialD _))
    ((h _ _).partialD _)).trans ?_
  rw [push_sub x ((h _ _).partialD _) ((h _ _).partialD _)]
  unfold hor ver
  rw [push_horizontal x (h _ _), push_vertical x (h _ _), push_vertical x (h _ _),
    sub_zero, add_zero]

theorem push_differential {B : Three (E × ℂ)} (hh : ∀ u v w, Test (B u v w))
    (u v : E) (x : E) :
    push (differential B (hor u) (hor v) a b) x =
      dir u (push (B (hor v) a b)) x - dir v (push (B (hor u) a b)) x := by
  rw [differential, push_sub x ((((hh _ _ _).partialD _).sub
    ((hh _ _ _).partialD _)).add ((hh _ _ _).partialD _)) ((hh _ _ _).partialD _),
    push_add x (((hh _ _ _).partialD _).sub ((hh _ _ _).partialD _)) ((hh _ _ _).partialD _),
    push_sub x ((hh _ _ _).partialD _) ((hh _ _ _).partialD _)]
  unfold hor ver
  rw [push_horizontal x (hh _ _ _), push_horizontal x (hh _ _ _),
    push_vertical x (hh _ _ _), push_vertical x (hh _ _ _), add_zero, sub_zero]

theorem differentiable {f : E × ℂ → ℝ} (hf : Test f) (x : E) :
    DifferentiableAt ℝ (push f) x := by
  have hd := derivative hf.smooth hf.compact x
  exact (hd.comp (f := ContinuousLinearMap.inl ℝ E ℂ) x
    (ContinuousLinearMap.inl ℝ E ℂ).hasFDerivAt).differentiableAt

theorem dir_differentiable {f : E × ℂ → ℝ} (hf : Test f) (x u : E) :
    DifferentiableAt ℝ (dir u (push f)) x := by
  have he : dir u (push f) = push (dir (hor u) f) :=
    funext fun y => (push_horizontal y hf u).symm
  rw [he]
  exact differentiable (hf.partialD _) x

include hJ h in
theorem push_hessian
    (hinv : A (product J a) (product J b) = A a b) (u v x : E) :
    push (differential (conjugate (product J) A) (hor u) (hor v) a b) x =
      hessian J (push (A a b)) u v x := by
  rw [push_differential (conjugate_test _ h), push_conjugate J hJ h hinv,
    push_conjugate J hJ h hinv, hessian]
  have hv := dir_differentiable (h a b) x (J v)
  have hu := dir_differentiable (h a b) x (J u)
  unfold dir at hv hu ⊢
  rw [fderiv_const_mul hv, fderiv_const_mul hu]
  simp [mul_sub]

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
