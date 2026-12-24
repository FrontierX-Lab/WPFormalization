import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDirections

/-! The horizontal lift has zero conformal divergence and determines the frame rotation. -/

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



variable {p : E × ℂ} {φ : E × ℂ → ℝ} {f : E × ℂ → ℂ}
    (J : E →L[ℝ] E) (v : E)

local notation "s₀" => basePair J v

theorem horizontal_metric (hs : ContDiff ℝ ∞ φ) (h : Equation Z (asComplex φ) p) :
    let L := lift Z s₀ (asComplex φ)
    dir (v, L p) φ p = -2 * (dz Z L p).re := by
  have he := rd_pair_sum (asComplex φ) J p v (lift Z s₀ (asComplex φ) p)
  rw [rd_real hs.contDiffAt,dz_real_conjugate hs,dz_real_conjugate hs] at he
  have ht := congrArg Complex.re he
  dsimp only
  rw [h.dz_lift]
  simp at ht ⊢
  linarith

theorem horizontal_first (h : Equation Z f p) :
    let a := lift Z s₀ f p
    rd (v, a) (dz Z f) p = dz Z (dz s₀ f) p + a * dz Z (dz Z f) p := by
  have hh := h.lift_cc s₀
  unfold mixed at hh
  have ha : dz Z (dz (mirror Z) f) p = area f p := h.2.2.self_of_nhds
  dsimp only
  rw [rd_pair_sum _ J,dz_comm s₀ Z h.smooth,dz_comm (mirror s₀) Z h.smooth,
    dz_comm (mirror Z) Z h.smooth,ha,hh]
  ring

theorem phase_derivative (h : Equation Z f p) (w : ℂ) :
    let L := lift Z s₀ f
    rd (ver E w) (dz Z L) p =
      -(w * rd (v, L p) (dz Z f) p + rd (ver E w) L p * dz Z f p) := by
  let L := lift Z s₀ f
  have he : dz Z L =ᶠ[𝓝 p] -dz s₀ f - L * dz Z f := h.near.mono fun _ hy => hy.dz_lift _
  have hl : SmoothAt L p := lift_smooth h.smooth _ _
  have hz := dz_smooth h.smooth Z
  have ht : SmoothAt (L * dz Z f) p := hl.mul hz
  have hc := horizontal_first J v h
  have hk : dz (mirror Z) (dz Z L) p = -dz (mirror Z) L p * dz Z f p := h.bar_lift s₀
  change rd (ver E w) (dz Z L) p =
    -(w * rd (v, L p) (dz Z f) p + rd (ver E w) L p * dz Z f p)
  rw [rd_fibre,rd_fibre,hk,dz_congr he,dz_sub Z (f := -dz s₀ f) (dz_smooth h.smooth s₀).neg ht,
    dz_neg,dz_mul Z hl hz,hc]
  ring

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
