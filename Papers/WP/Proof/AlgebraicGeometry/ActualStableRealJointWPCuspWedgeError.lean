import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLeviBounds

/-! The wedge error is dominated by the sum of the mixed and vertical energy bounds. -/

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

variable {b c : E}
local notation "b₁" => hor b
local notation "b₂" => hor c
local notation "J₁" => hor (J b)
local notation "J₂" => hor (J c)
local notation "HH" f:max => hessian JJ f
local notation "W" g:max f:max => twoTwo (HH g) (HH f) b₁ b₂ AA BB p

theorem wedge_error (ht : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ t q)
    (hb : ‖DR b₁‖ ≤ M) (hb' : ‖DR J₁‖ ≤ M)
    (hc : ‖DR b₂‖ ≤ M) (hc' : ‖DR J₂‖ ≤ M)
    (ha : (DA AA) ^ 2 ≤ G) (hd : (DA BB) ^ 2 ≤ G)
    (hr : (DR AA) ^ 2 ≤ G) (hs : (DR BB) ^ 2 ≤ G)
    (hh : ‖hessian JJ (cut n) AA BB p‖ * ‖t p‖ ≤ G)
    (hab : ‖(HH v) b₁ b₂ p‖ ≤ M)
    (h₁ : ((HH v) b₁ AA p) ^ 2 ≤ G) (h₂ : ((HH v) b₁ BB p) ^ 2 ≤ G)
    (h₃ : ((HH v) b₂ AA p) ^ 2 ≤ G) (h₄ : ((HH v) b₂ BB p) ^ 2 ≤ G) :
    ‖W (cut n * t) v - (cut n) p * (W t v)‖ ≤ 13 * G * M := by
  have hp : (DA(JJ AA)) ^ 2 ≤ G := by
    rw [show JJ AA = BB from Prod.ext (map_zero J) (mul_one _)]
    exact hd
  have hq : (DA(JJ BB)) ^ 2 ≤ G := by
    rw [show JJ BB = -AA from Prod.ext (by simp [prodJ, ver]) Complex.I_mul_I,
      show DA (-AA) = -DA AA from map_neg _ _, neg_sq]
    exact ha
  have h₅ := mixed_error_bound J ht b AA ha hp hb hb' h₄
  have h₆ := mixed_error_bound J ht b BB hd hq hb hb' h₃
  have h₇ := mixed_error_bound J ht c AA ha hp hc hc' h₂
  have h₈ := mixed_error_bound J ht c BB hd hq hc hc' h₁
  have h₉ : ‖(δH AA BB) * (HH v) b₁ b₂ p‖ ≤ 5 * G * M := by
    rw [norm_mul]
    exact mul_le_mul (vertical_error_bound J ht ha hd hr hs hh) hab (norm_nonneg _)
      (mul_nonneg (by norm_num) ((sq_nonneg _).trans ha))
  have he : W (cut n * t) v - (cut n) p * (W t v) =
      -((δH b₁ AA) * (HH v) b₂ BB p) + (δH b₁ BB) * (HH v) b₂ AA p +
      (δH b₂ AA) * (HH v) b₁ BB p - (δH b₂ BB) * (HH v) b₁ AA p +
      (δH AA BB) * (HH v) b₁ b₂ p := by
    unfold twoTwo
    linear_combination (hessian JJ v AA BB p) * cut_base_error J (n := n) ht b c
  rw [he]
  have he' (x y : ℝ) {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
      ‖x + y‖ ≤ a + b := (norm_add_le _ _).trans (add_le_add hx hy)
  have hs' (x y : ℝ) {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
      ‖x - y‖ ≤ a + b := (norm_sub_le _ _).trans (add_le_add hx hy)
  have hn := (norm_neg _).le.trans h₅
  exact (he' _ _ (hs' _ _ (he' _ _ (he' _ _ hn h₆) h₇) h₈) h₉).trans_eq (by ring)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
