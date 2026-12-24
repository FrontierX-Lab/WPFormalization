import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLeviErrors

/-! Young bounds for the four mixed terms and the vertical term. -/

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

theorem mixed_error_bound (ht : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ t q)
    (b : E) (d : E × ℂ) {m : ℝ}
    (h₀ : (DA d) ^ 2 ≤ G) (h₁ : (DA(JJ d)) ^ 2 ≤ G)
    (hb : ‖DR(hor b)‖ ≤ M) (hb' : ‖DR(hor (J b))‖ ≤ M) (hm : m ^ 2 ≤ G) :
    ‖(δH (hor b) d) * m‖ ≤ 2 * G * M := by
  rw [cut_mixed_error J ht, mul_assoc, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) norm_prefactor).trans ?_
  rw [sub_mul, mul_right_comm _ _ m, mul_right_comm _ (DR(hor (J b))) m]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul (_ * m) (DR(hor (J b))), two_mul, add_mul]
  have hp := (sq_nonneg _).trans hm
  exact add_le_add (mul_le_mul (real_product_bound h₁ hm) hb (norm_nonneg _) hp)
    (mul_le_mul (real_product_bound h₀ hm) hb' (norm_nonneg _) hp)

theorem vertical_error_bound (ht : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ t q)
    (ha : (DA AA) ^ 2 ≤ G) (hb : (DA BB) ^ 2 ≤ G)
    (hr : (DR AA) ^ 2 ≤ G) (hs : (DR BB) ^ 2 ≤ G)
    (hh : ‖hessian JJ (cut n) AA BB p‖ * ‖t p‖ ≤ G) :
    ‖δH AA BB‖ ≤ 5 * G := by
  rw [cut_vertical_error J ht]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, mul_assoc, norm_mul Q]
  have hv := mul_le_of_le_one_left
    (norm_nonneg (2 * (DA AA * DR AA + DA BB * DR BB))) norm_prefactor
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hv
  have he := (norm_add_le _ _).trans
    (add_le_add (real_product_bound ha hr) (real_product_bound hb hs))
  rw [norm_mul (2 : ℝ), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (add_le_add hh (hv.trans (mul_le_mul_of_nonneg_left he (by norm_num)))).trans_eq
    (by ring)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
