import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSlice
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleTrace

/-! The local difference of the Deligne square and the trace pairing is a vertical Hessian. -/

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


def imaginary (f : E → ℂ) : E → ℝ := fun x => (f x).im

theorem rd_im {f : E → ℂ} {x : E} (h : SmoothAt f x) (a : E) :
    (rd a f x).im = dir a (imaginary f) x := by
  have hd := (Complex.imCLM.hasFDerivAt.comp x
    (h.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact (congrArg (fun t : E →L[ℝ] ℝ => t a) hd).symm

theorem rd_im_twice {f : E → ℂ} (h : ContDiff ℝ ∞ f) (a b x : E) :
    (rd a (rd b f) x).im = dir a (dir b (imaginary f)) x := by
  have he : imaginary (rd b f) = dir b (imaginary f) :=
    funext fun _ => rd_im h.contDiffAt _
  rw [rd_im (rd_smooth h.contDiffAt _), he]

local notation "a₀" => ver E 1
local notation "b₀" => ver E Complex.I
local notation "Z" => (ver E 1, ver E Complex.I)

theorem mixed_vertical (J : E →L[ℝ] E) {f : E × ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (x : E) (z : ℂ) :
    (mixed Z Z f (x, z)).im =
      -π * hessian Radial.J (Relative.restrict x (imaginary f)) 1 Complex.I z := by
  have hi : ContDiff ℝ ∞ (imaginary f) := Complex.imCLM.contDiff.comp hf
  rw [Relative.restrict_hessian x J hi,vertical_hessian (map_zero J),expansion hf.contDiffAt,
    rd_comm a₀ b₀ hf.contDiffAt,sub_self,mul_zero,add_zero]
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,Complex.div_ofReal_im,
    Complex.add_im,rd_im_twice hf,rd_im_twice hf]
  field_simp

def basePair (J : E →L[ℝ] E) (u : E) := (hor u, hor (J u))

def residual (J : E →L[ℝ] E) (φ : E × ℂ → ℝ) (u v : E) :=
  imaginary (geo Z (basePair J u) (basePair J v) (asComplex φ))

theorem residual_smooth (J : E →L[ℝ] E) {φ : E × ℂ → ℝ} (h : ContDiff ℝ ∞ φ) (u v : E) :
    ContDiff ℝ ∞ (residual J φ u v) := by
  change ContDiff ℝ ∞ (Complex.imCLM ∘ geo Z (basePair J u) (basePair J v) (asComplex φ))
  apply Complex.imCLM.contDiff.comp
  exact contDiff_iff_contDiffAt.mpr fun _ => geo_smooth (asComplex_smooth h.contDiffAt) _ _ _

def deformation (J : E →L[ℝ] E) (φ : E × ℂ → ℝ) (u : E) :=
  beltrami Z (basePair J u) φ

theorem coefficient_square (J : E →L[ℝ] E) {φ : E × ℂ → ℝ} (h : ContDiff ℝ ∞ φ)
    (u v : E) (p : E × ℂ) (he : Equation Z (asComplex φ) p) :
    let A := hessian (product J) φ
    2 * π ^ 2 * twoTwo A A (hor u) (hor v) a₀ b₀ p =
      -4 * Real.exp (φ p) * residual J φ u v p := by
  have ha : product J a₀ = b₀ := Prod.ext (map_zero J) (mul_one _)
  have hb : product J b₀ = -a₀ := Prod.ext ((map_zero J).trans neg_zero.symm) Complex.I_mul_I
  have ht (r : E) : pair (product J) (hor r) = basePair J r := by
    simp [pair,basePair,product,hor]
  have hz : pair (product J) a₀ = Z := Prod.ext rfl ha
  rw [← hz] at he
  have h' := hessian_square (product J) h (hor u) (hor v) a₀ (by rw [ha,hb]) he
  rw [ha,ht,ht,hz,area_ofReal,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,← mul_assoc] at h'
  exact h'

theorem differential_identity (J : E →L[ℝ] E) {φ : E × ℂ → ℝ} (h : ContDiff ℝ ∞ φ)
    (u v x : E) (z : ℂ) (he : Equation Z (asComplex φ) (x, z)) :
    let A := hessian (product J) φ
    2 * π ^ 2 * twoTwo A A (hor u) (hor v) a₀ b₀ (x, z) =
      traceWedge (deformation J φ u (x, z)) (deformation J φ v (x, z)) +
      4 * π * hessian Radial.J (Relative.restrict x (residual J φ u v)) 1 Complex.I z := by
  have hg : ContDiff ℝ ∞ (geo Z (basePair J u) (basePair J v) (asComplex φ)) :=
    contDiff_iff_contDiffAt.mpr fun _ => geo_smooth (asComplex_smooth h.contDiffAt) _ _ _
  dsimp only
  rw [coefficient_square J h _ _ _ he,deformation,deformation,trace_polarization he,
    Complex.sub_im,mixed_vertical J hg,area_ofReal,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  unfold residual
  simp only [imaginary]
  ring

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
