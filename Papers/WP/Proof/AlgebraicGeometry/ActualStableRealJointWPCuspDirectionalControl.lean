import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspShellProduct

/-! A common majorant for all mixed and vertical terms in one direction. -/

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


variable [FiniteDimensional ℝ E]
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


theorem directional_control (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ C, CompleteDisk r (fun z => u (y, z)))
    (hg : ∀ᶠ p in 𝓝 (o), ContDiffAt ℝ ∞ l p)
    (he : ∀ᶠ p in 𝓝 (o), p.2 ≠ 0 → t =ᶠ[𝓝 p] verticalLog u + l)
    (b c : E) (d : ℂ) (hd : ‖d‖ = 1) :
    ∃ G : ℂ → ℝ, (∃ s > 0, IntegrableOn G (ball (0 : ℂ) s)) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → 0 ≤ G z ∧ (hV b d z)^2 ≤ G z ∧ (hV c d z)^2 ≤ G z ∧
      (dir (ver E d) t (a,z))^2 ≤ G z ∧
      ∀ n : ℕ, (dir (ver E d) (cut n) (a,z))^2 ≤ G z ∧
        ‖ddA n z‖ * ‖t (a,z)‖ ≤ G z := by
  obtain ⟨A, ha, hA⟩ := ratio_bound hr hu hc hg he b d
  obtain ⟨M, hm, hM⟩ := cutoff_cost_bound (u := u) (t := t) (a := a) J d hd ha
  obtain ⟨s, hs, hi⟩ := control_integrable hr (hc a (mem_ball_self hr))
  have hv : ∃ s > 0, IntegrableOn (fun z => M * (vol z)) (ball (0 : ℂ) s) :=
    ⟨s, hs, hi.const_mul M⟩
  refine ⟨_, add_mass (add_mass (mixed_levi J hr hu hc b d) (mixed_levi J hr hu hc c d)) hv, ?_⟩
  filter_upwards [hA] with z hz hn
  obtain ⟨ht, _, hh⟩ := hz hn
  obtain ⟨h₁, h₂⟩ := hM z hn ht hh
  have hj := (sq_nonneg _).trans h₁
  let T := (hV b d z)^2 + (hV c d z)^2
  have hp : 0 ≤ T := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hq : M * (vol z) ≤ T + M * (vol z) := le_add_of_nonneg_left hp
  refine ⟨add_nonneg hp hj, ?_, ?_, h₁.trans hq, ?_⟩
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right hj)
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right hj)
  exact fun n => ⟨(h₂ n).1.trans hq, (h₂ n).2.trans hq⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
