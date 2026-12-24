import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleSpin

/-! Differentiation of the moving orthonormal coframe along an arbitrary horizontal path. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} (C : Relative.Cover ι J x)

local notation "a₀" => ver E 1
local notation "b₀" => ver E Complex.I
local notation "Z" => (ver E 1, ver E Complex.I)
variable {C} (A : Curvature C)



variable {p : E × ℂ} {φ : E × ℂ → ℝ} (J : E →L[ℝ] E) (v : E)
    {c : ℝ → E × ℂ} {t : ℝ → ℂ} {θ κ : ℝ → ℝ}
local notation "L₁" => lift Z (basePair J v) (asComplex φ)

def translation (φ : E × ℂ → ℝ) (c : ℝ → E × ℂ) (t : ℝ → ℂ) (θ : ℝ → ℝ) (s : ℝ) :=
  root φ (c s) * (Complex.exp (-Complex.I * θ s) * t s)

theorem translation_jet (hs : ContDiff ℝ ∞ φ) (h : Equation Z (asComplex φ) p)
    (hc : c 0 = p) (hd : HasDerivAt c (v, L₁ p) 0)
    (ht : HasDerivAt t (rd (ver E (t 0)) L₁ p) 0) (h₀ : θ 0 = 0)
    (hθ : HasDerivAt θ (dz Z L₁ p).im 0) :
    HasDerivAt (translation φ c t θ) (root φ p * tangent J φ v p * conj (t 0)) 0 := by
  have hr := ((root_smooth (φ := φ) (x := c 0) hs.contDiffAt).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hk := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hθ
  have he := hr.mul (((hk.const_mul (-Complex.I)).cexp).mul ht)
  rw [← coframe_derivative J v hs h]
  convert he using 1
  · rfl
  simp only [Function.comp_apply,Complex.ofRealCLM_apply,hc,h₀,rd,Pi.mul_apply,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]
  ring

def spin (φ : E × ℂ → ℝ) (c : ℝ → E × ℂ) (t : ℝ → ℂ) (κ : ℝ → ℝ) (s : ℝ) :=
  (-1 / 4) * dir (ver E (Complex.I * t s)) φ (c s) + κ s / 2

theorem spin_jet (hs : ContDiff ℝ ∞ φ) (h : Equation Z (asComplex φ) p)
    (hc : c 0 = p) (hd : HasDerivAt c (v, L₁ p) 0)
    (ht : HasDerivAt t (rd (ver E (t 0)) L₁ p) 0)
    (hκ : HasDerivAt κ (rd (ver E (t 0)) (dz Z L₁) p).im 0) :
    HasDerivAt (spin φ c t κ) 0 0 := by
  let D := rd (ver E (t 0)) L₁ p
  have hv : HasDerivAt (fun s => ver E (Complex.I * t s)) (ver E (Complex.I * D)) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : E)).prodMk (ht.const_mul Complex.I)
  have hr := ((hs.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).differentiable
    (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have he := ((hr.clm_apply hv).const_mul (-1 / 4)).add (hκ.div_const 2)
  have hq := spin_derivative J v hs h (t 0)
  have hu (a w : E × ℂ) : dir a (dir w φ) p = fderiv ℝ (fderiv ℝ φ) p a w := by
    have hk := ((hs.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).differentiable (by simp) p)
    exact congrArg (fun L : (E × ℂ) →L[ℝ] ℝ => L a)
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hk.hasFDerivAt).fderiv
  rw [hu,dir] at hq
  convert he using 1
  · rfl
  simp only [Function.comp_apply,hc,D]
  linarith only [hq]

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
