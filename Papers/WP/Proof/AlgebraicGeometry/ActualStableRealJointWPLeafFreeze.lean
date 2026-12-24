import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafGauge

/-! Recovery of leafwise developing metrics and vertical Wirtinger derivatives. -/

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

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary


open Physical.Liouville Relative
variable {d : ℕ}
local notation "B" => Model d × ℂ
local notation "J" => Hermitian.J d
local notation "K" => prodJ (J)
local notation "u" => ver (Model d) 1
local notation "v" => ver (Model d) Complex.I
variable {z : ℂ} {φ : Model d × ℂ → ℝ} {p : Model d × ℂ}

variable {W : Model d × ℂ → ℝ}
local notation "Z" => (ver (Model d) 1, ver (Model d) Complex.I)

theorem leaf_metric (hw : ContDiff ℝ ∞ W) (hg : LeafGauge W p) :
    ContDiffAt ℝ ∞ (nativeLog W) p ∧
    ∃ b : ℂ → ℂ, ∀ᶠ w in 𝓝 p.2, AnalyticAt ℂ b w ∧ PullMetric (nativeLog W (p.1, w)) b w := by
  obtain ⟨a, b, c, he⟩ := hg
  constructor
  · have hs : ContDiff ℝ ∞ (hessian (product (J)) W u v) :=
      contDiff_const.mul ((smooth_dir (smooth_dir hw _) _).sub (smooth_dir (smooth_dir hw _) _))
    have hp := leaf_coefficient (p := p) hw he
    exact (contDiffAt_const.mul hs.contDiffAt).log (by rw [hp]; exact (Real.exp_pos _).ne')
  refine ⟨b, ?_⟩
  filter_upwards [he.eventually_nhds] with w hw'
  have h := leaf_coefficient (p := (p.1, w)) hw hw'
  rw [nativeLog, h, Real.log_exp]
  exact ⟨hw'.self_of_nhds.2.1, hw'.self_of_nhds.2.2.1⟩

def freeze (x : Model d) (p : B) : B := (x, p.2)

theorem freeze_rd (x : Model d) (f : B → ℂ) (hf : ∀ q, SmoothAt f q) (w : ℂ) :
    rd (ver (Model d) w) (f ∘ freeze x) = rd (ver (Model d) w) f ∘ freeze x := by
  funext q
  have ha : HasFDerivAt (freeze x)
      ((0 : B →L[ℝ] Model d).prod (ContinuousLinearMap.snd ℝ (Model d) ℂ)) q :=
    (hasFDerivAt_const (𝕜 := ℝ) x q).prodMk hasFDerivAt_snd
  have hh := ((hf (freeze x q)).differentiableAt (by simp)).hasFDerivAt.comp q ha
  rw [rd, hh.fderiv]
  rfl

theorem freeze_dz (x : Model d) (f : B → ℂ) (hf : ∀ q, SmoothAt f q) (w : ℂ) :
    dz (u, ver (Model d) w) (f ∘ freeze x) = dz (u, ver (Model d) w) f ∘ freeze x := by
  funext q
  simp only [dz, freeze_rd x f hf, Function.comp_apply]

theorem freeze_mixed (x : Model d) (f : B → ℂ) (hf : ∀ q, SmoothAt f q) :
    Liouville.mixed Z Z (f ∘ freeze x) = Liouville.mixed Z Z f ∘ freeze x := by
  have ht : mirror Z = (u, ver (Model d) (-Complex.I)) := Prod.ext rfl
    (Prod.ext neg_zero rfl)
  rw [Liouville.mixed, Liouville.mixed, ht, freeze_dz x f hf, freeze_dz x _ (fun q => dz_smooth
    (hf q) _)]

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
