import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspJointControl

/-! The local product rule for the real Hessian on an annular chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}


variable {t l : E × ℂ → ℝ} (J : E →L[ℝ] E)
local notation "JJ" => prodJ J
local notation "hH" i:max j:max z:max => hessian (JJ) u (hor i) (hor j) (a,z)
local notation "hV" i:max j:max z:max => hessian (JJ) u (hor i) (ver E j) (a,z)
local notation "C" => ball a r


local notation "o" => (a, (0 : ℂ))
local notation "L" => logControl (fun z => u (a, z))
local notation "cut" n:max => (fun p : E × ℂ => annulus ((n : ℝ) + 1) (Prod.snd p))


local notation "AA" => ver E 1
local notation "BB" => ver E Complex.I
local notation "vol" z:max => cost z * L z
local notation "ddA" n:max z:max => hessian (JJ) (cut n) AA BB (a,z)


variable {p : E × ℂ} {n : ℕ} {G M : ℝ}
local notation "Q" => (4 * π)⁻¹


theorem local_dir_mul (hu : ContDiffAt ℝ ∞ u p) (hv : ContDiffAt ℝ ∞ v p) (b : E × ℂ) :
    dir b (u * v) p = dir b u p * v p + u p * dir b v p := by
  unfold dir
  rw [((hu.differentiableAt (by simp)).hasFDerivAt.mul
    (hv.differentiableAt (by simp)).hasFDerivAt).fderiv]
  simp
  ring

theorem derivative_product (hu : ContDiff ℝ ∞ u)
    (hv : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ v q) (b c : E × ℂ) :
    dir b (dir c (u * v)) p = dir b (dir c u) p * v p + u p * dir b (dir c v) p +
      dir c u p * dir b v p + dir b u p * dir c v p := by
  have he : dir c (u * v) =ᶠ[𝓝 p] dir c u * v + u * dir c v :=
    hv.mono fun _ hw => local_dir_mul hu.contDiffAt hw c
  have hu' := hu.contDiffAt (x := p)
  have hv' := hv.self_of_nhds
  have h₁ : ContDiffAt ℝ ∞ (dir c u * v) p := (smooth_direction hu' c).mul hv'
  have h₂ : ContDiffAt ℝ ∞ (u * dir c v) p := hu'.mul (smooth_direction hv' c)
  have h : dir b (dir c (u * v)) p = dir b (dir c u * v) p + dir b (u * dir c v) p := by
    change fderiv ℝ (dir c (u * v)) p b = _
    rw [he.fderiv_eq, fderiv_add (h₁.differentiableAt (by simp))
      (h₂.differentiableAt (by simp))]
    rfl
  rw [h, local_dir_mul (smooth_direction hu' _) hv', local_dir_mul hu' (smooth_direction hv' _)]
  ring

theorem hessian_product (hu : ContDiff ℝ ∞ u)
    (hv : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ v q) (b c : E × ℂ) :
    hessian JJ (u * v) b c p - u p * hessian JJ v b c p =
      hessian JJ u b c p * v p + Q * (dir (JJ c) u p * dir b v p + dir b u p * dir (JJ c) v p -
        (dir (JJ b) u p * dir c v p + dir c u p * dir (JJ b) v p)) := by
  simp only [hessian, derivative_product hu hv]
  ring

theorem cut_smooth (n : ℕ) : ContDiff ℝ ∞ (cut n) :=
  (annulus_smooth (by positivity)).comp contDiff_snd

theorem cut_horizontal (n : ℕ) (b : E) : dir (hor b) (cut n) = 0 := by
  funext x
  have hs := ((annulus_smooth (a := ((n : ℝ) + 1))
    (by positivity)).differentiable (by simp) x.2).hasFDerivAt
  change fderiv ℝ ((annulus ((n : ℝ) + 1)) ∘ Prod.snd) x (hor b) = 0
  rw [(hs.comp x (hasFDerivAt_snd (𝕜 := ℝ))).fderiv]
  exact map_zero (fderiv ℝ (annulus ((n : ℝ) + 1)) x.2)

theorem cut_horizontal_levi (n : ℕ) (b : E) (w : E × ℂ) :
    hessian JJ (cut n) (hor b) w p = 0 := by
  have hp : JJ (hor b) = hor (J b) := Prod.ext rfl (mul_zero _)
  rw [hessian, hp, commute_direction (cut_smooth _).contDiffAt (hor b),
    cut_horizontal, cut_horizontal]
  simp [dir]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
