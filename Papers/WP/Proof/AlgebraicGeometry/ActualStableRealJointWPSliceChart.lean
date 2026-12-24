import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceCuff

/-! Real coefficient of the fibre square in complex coordinates. -/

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
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville


open Origin
variable {d : ℕ} {p : RealModel d} {f : RealModel d → ℝ} {q : Model d → ℝ}
local notation "c" => complexify d
local notation "e" => horizontal d
local notation "j" => SmoothCurves.rotation d
local notation "r" => SmoothCurves.rotation d (horizontal d)

theorem chart_second (a : ℝ) (hq : ContDiffAt ℝ ∞ q (c p))
    (he : ∀ᶠ y in 𝓝 p, f y = a * q (c y)) (v w : RealModel d) :
    dir v (dir w f) p = a * dir (c v) (dir (c w) q) (c p) := by
  have h₁ : dir w f =ᶠ[𝓝 p] fun y => a * dir (c w) q (c y) := by
    filter_upwards [he.eventually_nhds, (c).continuous.continuousAt.eventually
      ((hq.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))] with y hy ht
    have h : f =ᶠ[𝓝 y] fun z => a * (q ∘ c) z := hy
    have hd := ht.differentiableAt one_ne_zero
    unfold dir
    rw [h.fderiv_eq, fderiv_const_mul (hd.comp y (c).differentiableAt),
      fderiv_comp y hd (c).differentiableAt, ContinuousLinearEquiv.fderiv]
    rfl
  have hs : ContDiffAt ℝ ∞ (dir (c w) q) (c p) :=
    (hq.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hd := hs.differentiableAt (by simp)
  change fderiv ℝ (dir w f) p v = _
  rw [h₁.fderiv_eq]
  change fderiv ℝ (fun y => a * (dir (c w) q ∘ c) y) p v = _
  rw [fderiv_const_mul (hd.comp p (c).differentiableAt), fderiv_comp p hd (c).differentiableAt,
    ContinuousLinearEquiv.fderiv]
  rfl

theorem chart_levi (a : ℝ) (hq : ContDiffAt ℝ ∞ q (c p))
    (he : ∀ᶠ y in 𝓝 p, f y = a * q (c y)) :
    leviCoefficient f p = a * hessian (Hermitian.J d) q (c e) (c r) (c p) := by
  have hf : ContDiffAt ℝ ∞ f p :=
    (contDiffAt_const.mul (hq.comp p (c).contDiff.contDiffAt)).congr_of_eventuallyEq he
  have ht : leviCoefficient f p = hessian (j) f e r p := by
    unfold hessian dir leviCoefficient
    simp only [second_directional _ _ hf]
    simp only [rotation_two, map_neg]
    ring
  have hc (w : RealModel d) : Hermitian.J d (c w) = c (j w) := (complex_rotation w).symm
  rw [ht, hessian, hessian, hc, hc, chart_second a hq he, chart_second a hq he]
  ring

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
