import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspWedgeLimit

/-! Elementary local bounds on the reference curvature. -/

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

local notation "Wz" g:max f:max z:max => twoTwo (HH g) (HH f) b₁ b₂ AA BB (a, z)
local notation "Fn" n:max z:max =>
  ((Wz (cut n * t) l z + Wz (cut n * t) v z) - (cut n) (a,z) * (Wz t l z + Wz t v z))


local notation "At" i:max j:max z:max => hessian JJ l i j (a, z)
local notation "Bt" i:max j:max z:max => hessian JJ v i j (a, z)


theorem reference_bounds (hl : ContDiffAt ℝ ∞ l (o)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ‖At b₁ b₂ z‖ ≤ N ∧
      (At b₁ AA z) ^ 2 ≤ N ∧ (At b₁ BB z) ^ 2 ≤ N ∧
      (At b₂ AA z) ^ 2 ≤ N ∧ (At b₂ BB z) ^ 2 ≤ N := by
  have ht (i j) : ContinuousAt (fun z => At i j z) (0 : ℂ) := by
    have hh : ContDiffAt ℝ ∞ ((HH l) i j) (o) :=
      contDiffAt_const.mul ((smooth_direction (smooth_direction hl _) _).sub
        (smooth_direction (smooth_direction hl _) _))
    exact hh.continuousAt.comp (f := fun z => (a, z)) (continuousAt_const.prodMk continuousAt_id)
  let F := fun z => ‖At b₁ b₂ z‖ + (At b₁ AA z) ^ 2 + (At b₁ BB z) ^ 2 +
    (At b₂ AA z) ^ 2 + (At b₂ BB z) ^ 2
  have hc : ContinuousAt F (0 : ℂ) :=
    ((((ht _ _).norm.add ((ht _ _).pow 2)).add ((ht _ _).pow 2)).add
      ((ht _ _).pow 2)).add ((ht _ _).pow 2)
  refine ⟨F 0 + 1, by dsimp [F]; positivity, ?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one (F 0)))] with z hz
  have h₀ := norm_nonneg (At b₁ b₂ z)
  have h₁ := sq_nonneg (At b₁ AA z)
  have h₂ := sq_nonneg (At b₁ BB z)
  have h₃ := sq_nonneg (At b₂ AA z)
  have h₄ := sq_nonneg (At b₂ BB z)
  dsimp only [F] at hz ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
