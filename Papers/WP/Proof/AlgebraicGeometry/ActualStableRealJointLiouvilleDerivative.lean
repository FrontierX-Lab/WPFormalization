import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPhysical

/-! Wirtinger derivatives on real spaces for fibre and base coordinates of a hyperbolic family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


open scoped ComplexConjugate
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev SmoothAt (f : E → ℂ) (x : E) := ContDiffAt ℝ ∞ f x

def rd (v : E) (f : E → ℂ) (x : E) := fderiv ℝ f x v

def mirror (a : E × E) : E × E := (a.1,-a.2)

def dz (a : E × E) (f : E → ℂ) (x : E) := 2⁻¹ * rd a.1 f x - Complex.I / 2 * rd a.2 f x

variable {f g : E → ℂ} {x : E}

theorem rd_smooth (h : SmoothAt f x) (v : E) : SmoothAt (rd v f) x :=
  (h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const

theorem dz_smooth (h : SmoothAt f x) (a : E × E) : SmoothAt (dz a f) x :=
  (contDiffAt_const.mul (rd_smooth h _)).sub (contDiffAt_const.mul (rd_smooth h _))

theorem dz_congr (h : f =ᶠ[𝓝 x] g) (a : E × E) : dz a f x = dz a g x := by
  simp only [dz,rd,h.fderiv_eq]

theorem dz_sub (a : E × E) (hf : SmoothAt f x) (hg : SmoothAt g x) :
    dz a (f - g) x = dz a f x - dz a g x := by
  simp only [dz,rd,fderiv_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    _root_.sub_apply]
  ring

theorem dz_mul (a : E × E) (hf : SmoothAt f x) (hg : SmoothAt g x) :
    dz a (f * g) x = dz a f x * g x + f x * dz a g x := by
  simp only [dz,rd,fderiv_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    _root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem dz_neg (a : E × E) (f : E → ℂ) : dz a (-f) x = -dz a f x := by
  simp only [dz,rd,fderiv_neg,_root_.neg_apply]
  ring

theorem dz_exp (a : E × E) (hf : SmoothAt f x) :
    dz a (fun y => Complex.exp (f y)) x = Complex.exp (f x) * dz a f x := by
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.cexp.fderiv
  simp only [dz,rd,hd,_root_.smul_apply,smul_eq_mul]
  ring

theorem rd_comm (v w : E) (hf : SmoothAt f x) :
    rd v (rd w f) x = rd w (rd v f) x := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hd (a : E) : fderiv ℝ (rd a f) x = (fderiv ℝ (fderiv ℝ f) x).flip a := by
    change fderiv ℝ (fun y => fderiv ℝ f y a) x = _
    simpa using fderiv_clm_apply ((hf.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).differentiableAt
      (by simp)) (differentiableAt_const (c := a))
  rw [rd,rd,hd,hd]
  exact hs.eq v w

theorem rd_dz (v : E) (a : E × E) (hf : SmoothAt f x) :
    rd v (dz a f) x = dz a (rd v f) x := by
  have hp := ((rd_smooth hf a.1).differentiableAt (by simp)).hasFDerivAt
  have hq := ((rd_smooth hf a.2).differentiableAt (by simp)).hasFDerivAt
  have he := ((hp.const_mul (2⁻¹ : ℂ)).sub (hq.const_mul (Complex.I / 2))).fderiv
  rw [show rd v (dz a f) x = _ from congrArg (fun d : E →L[ℝ] ℂ => d v) he]
  rw [dz,rd_comm a.1 v hf,rd_comm a.2 v hf]
  simp [rd]

theorem dz_comm (a b : E × E) (hf : SmoothAt f x) :
    dz a (dz b f) x = dz b (dz a f) x := by
  rw [dz,dz,rd_dz _ b hf,rd_dz _ b hf,rd_dz _ a hf,rd_dz _ a hf]
  simp only [dz,rd_comm b.1 a.1 hf,rd_comm b.1 a.2 hf,rd_comm b.2 a.1 hf,rd_comm b.2 a.2 hf]
  ring

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
