import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanConnection

/-! Real derivatives along lifted and vertical directions in the developing coordinate. -/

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



variable {p : E × ℂ} {φ : E × ℂ → ℝ}

theorem rd_real_pair (s : E × E) (f : E → ℂ) (x : E) :
    rd s.1 f x = dz s f x + dz (mirror s) f x := by
  simp only [mirror,dz,rd,map_neg]
  ring

theorem rd_fibre (f : E × ℂ → ℂ) (p : E × ℂ) (w : ℂ) :
    rd (ver E w) f p = w * dz Z f p + conj w * dz (mirror Z) f p := by
  have he : ver E w = w.re • a₀ + w.im • b₀ := by
    ext <;> simp [ver,Complex.real_smul]
  have hk : w = (w.re : ℂ) + w.im * Complex.I := by simp
  rw [he]
  conv_rhs =>
    lhs
    lhs
    rw [hk]
  conv_rhs =>
    rhs
    lhs
    rw [hk]
  simp only [mirror,dz,rd,map_add,map_smul,map_neg,Complex.real_smul,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem rd_pair_sum (f : E × ℂ → ℂ) (J : E →L[ℝ] E) (p : E × ℂ) (v : E) (w : ℂ) :
    rd (v, w) f p =
      dz (basePair J v) f p + dz (mirror (basePair J v)) f p +
        (w * dz Z f p + conj w * dz (mirror Z) f p) := by
  rw [← rd_real_pair,← rd_fibre]
  exact congrArg (fun a => fderiv ℝ f p a) (show (v, w) = hor v + ver E w by simp [hor,ver])
    |>.trans (map_add _ _ _)

theorem dz_real_conjugate (h : ContDiff ℝ ∞ φ)
    (s : (E × ℂ) × (E × ℂ)) (p : E × ℂ) :
    dz (mirror s) (asComplex φ) p = conj (dz s (asComplex φ) p) := by
  have he : cc (asComplex φ) = asComplex φ := by
    funext y
    exact Complex.conj_ofReal _
  have hd := dz_cc (mirror s) (asComplex_smooth (x := p) h.contDiffAt)
  rwa [he,mirror_mirror] at hd

theorem rotation_real (h : ContDiff ℝ ∞ φ) (w : ℂ) (p : E × ℂ) :
    dir (ver E (Complex.I * w)) φ p = -2 * (w * dz Z (asComplex φ) p).im := by
  have he := rd_fibre (asComplex φ) p (Complex.I * w)
  rw [rd_real h.contDiffAt,dz_real_conjugate h] at he
  have hi := congrArg Complex.re he
  simp at hi
  simp
  linarith

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
