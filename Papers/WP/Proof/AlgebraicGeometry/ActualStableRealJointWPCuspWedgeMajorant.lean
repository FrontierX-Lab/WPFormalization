import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspSmoothReference

/-! A single bound for the annular corrections in both energy terms. -/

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


theorem double_wedge_bound {N P : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N) (hp : 0 ≤ P)
    (ht : ∀ᶠ q in 𝓝 (a, z), ContDiffAt ℝ ∞ t q)
    (ha : ‖At b₁ b₂ z‖ ≤ N ∧
      (At b₁ AA z) ^ 2 ≤ N ∧ (At b₁ BB z) ^ 2 ≤ N ∧
      (At b₂ AA z) ^ 2 ≤ N ∧ (At b₂ BB z) ^ 2 ≤ N)
    (hr : ‖dir J₁ t (a, z)‖ ≤ P ∧ ‖dir J₂ t (a, z)‖ ≤ P)
    (hv : 0 ≤ G ∧
        ‖hessian (JJ) v (hor b) (hor c) (a, z)‖ ≤ M ∧
        ‖dir (hor b) t (a, z)‖ ≤ M ∧ ‖dir (hor c) t (a, z)‖ ≤ M ∧
        ∀ d : ℂ, d = 1 ∨ d = Complex.I →
          (hessian (JJ) v (hor b) (ver E d) (a, z)) ^ 2 ≤ G ∧
          (hessian (JJ) v (hor c) (ver E d) (a, z)) ^ 2 ≤ G ∧
          (dir (ver E d) t (a, z)) ^ 2 ≤ G ∧
          ∀ n : ℕ, (dir (ver E d) (cut n) (a, z)) ^ 2 ≤ G ∧
            ‖hessian (JJ) (cut n) AA BB (a, z)‖ * ‖t (a, z)‖ ≤ G) (m : ℕ) :
    ‖Fn m z‖ ≤ 26 * (G + N) * (M + N + P) := by
  obtain ⟨hg, hab, hb, hc, h⟩ := hv
  obtain ⟨h₁, h₂, hd, hA⟩ := h 1 (Or.inl rfl)
  obtain ⟨h₃, h₄, he, hB⟩ := h Complex.I (Or.inr rfl)
  obtain ⟨hv', ha₁, ha₂, ha₃, ha₄⟩ := ha
  have hm' : M ≤ M + N + P := by linarith
  have hn' : N ≤ M + N + P := by linarith
  have hp' : P ≤ M + N + P := by linarith
  have hg' : G ≤ G + N := le_add_of_nonneg_right hn
  have hj : N ≤ G + N := le_add_of_nonneg_left hg
  have H {v : E × ℂ → ℝ} := wedge_error (v := v) J ht (hb.trans hm') (hr.1.trans hp') (hc.trans
    hm') (hr.2.trans hp')
    ((hA m).1.trans hg') ((hB m).1.trans hg') (hd.trans hg') (he.trans hg') ((hA m).2.trans hg')
  have hL := H (v := l) (hv'.trans hn') (ha₁.trans hj) (ha₂.trans hj)
    (ha₃.trans hj) (ha₄.trans hj)
  have hR := H (v := v) (hab.trans hm') (h₁.trans hg') (h₃.trans hg')
    (h₂.trans hg') (h₄.trans hg')
  rw [mul_add, add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add hL hR)).trans_eq (by ring)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
