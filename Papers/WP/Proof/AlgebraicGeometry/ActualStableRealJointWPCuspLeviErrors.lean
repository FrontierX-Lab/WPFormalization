import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLeviProduct

/-! All three components of the Hessian error introduced by a radial cutoff. -/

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


local notation "δH" w:max y:max =>
  hessian JJ (cut n * t) w y p - (cut n) p * hessian JJ t w y p
local notation "DA" i:max => dir i (cut n) p
local notation "DR" i:max => dir i t p

theorem real_product_bound {x y U : ℝ} (hx : x ^ 2 ≤ U) (hy : y ^ 2 ≤ U) :
    ‖x * y‖ ≤ U := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem norm_prefactor : ‖Q‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

theorem cut_base_error (ht : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ t q) (b c : E) :
    δH (hor b) (hor c) = 0 := by
  have hp (i : E) : JJ (hor i) = hor (J i) := Prod.ext rfl (mul_zero _)
  rw [hessian_product J (cut_smooth n) ht, cut_horizontal_levi, hp, hp]
  simp [cut_horizontal]

theorem cut_mixed_error (ht : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ t q) (b : E) (d : E × ℂ) :
    δH (hor b) d = Q * (DA (JJ d) * DR (hor b) - DA d * DR (hor (J b))) := by
  have hp : JJ (hor b) = hor (J b) := Prod.ext rfl (mul_zero _)
  rw [hessian_product J (cut_smooth n) ht, cut_horizontal_levi, hp]
  simp [cut_horizontal]

theorem cut_vertical_error (ht : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ t q) :
    δH AA BB = hessian JJ (cut n) AA BB p * t p -
      (Q * 2) * (DA AA * DR AA + DA BB * DR BB) := by
  have hp : JJ AA = BB := Prod.ext (map_zero J) (mul_one _)
  have hq : JJ BB = -AA := Prod.ext (by simp [ver, prodJ]) Complex.I_mul_I
  have hm (f : E × ℂ → ℝ) : dir (-AA) f p = -dir AA f p := map_neg _ _
  rw [hessian_product J (cut_smooth n) ht, hp, hq, hm, hm]
  ring

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
