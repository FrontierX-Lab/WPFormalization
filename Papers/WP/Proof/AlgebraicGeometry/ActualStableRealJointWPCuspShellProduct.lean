import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspRatioControl

/-! Uniform radial cutoff estimates on a product chart. -/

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


omit [FiniteDimensional ℝ E] in
theorem cutoff_second (n : ℕ) (z : ℂ) :
    ddA n z = dd (annulus ((n : ℝ) + 1)) z := by
  have hs : ContDiff ℝ ∞ (cut n) := (annulus_smooth (by positivity)).comp contDiff_snd
  exact (Relative.restrict_hessian a J hs z).symm

omit [FiniteDimensional ℝ E] in
theorem cutoff_first (n : ℕ) (a : E) (z d : ℂ) :
    dir (ver E d) (cut n) (a,z) = dir d (annulus ((n : ℝ) + 1)) z := by
  have hs : ContDiff ℝ ∞ (cut n) := (annulus_smooth (by positivity)).comp contDiff_snd
  exact (fibre_deriv (p := (a,z)) hs.contDiffAt d).symm

omit [FiniteDimensional ℝ E] in
theorem cutoff_cost_bound (d : ℂ) (hd : ‖d‖ = 1)
    {A : ℝ} (ha : 0 ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, z ≠ 0 →
      ‖t (a,z)‖ ≤ A * L z → (dir (ver E d) t (a,z))^2 ≤ A * cost z →
      (dir (ver E d) t (a,z))^2 ≤ M * (vol z) ∧
      ∀ n : ℕ, (dir (ver E d) (cut n) (a,z))^2 ≤ M * (vol z) ∧
        ‖ddA n z‖ * ‖t (a,z)‖ ≤ M * (vol z) := by
  obtain ⟨B, hb, hB⟩ := shell_bounds
  obtain ⟨D', hh, hD⟩ := shell_energy
  let M := max (max A D') (B * A)
  have hm : 0 ≤ M := (mul_nonneg hb ha).trans (le_max_right _ _)
  refine ⟨M, hm, ?_⟩
  intro z hn ht hs
  have hp := zero_le_one.trans (cost_ge z)
  have hl : 1 ≤ L z := le_add_of_nonneg_right (norm_nonneg _)
  have hv : cost z ≤ vol z := le_mul_of_one_le_right hp hl
  have hc : 0 ≤ vol z := hp.trans hv
  refine ⟨hs.trans (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) hv hp hm), ?_⟩
  intro n
  rw [cutoff_first, cutoff_second]
  refine ⟨(hD _ (by positivity) z hn d hd).trans
    (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) hv hp hm), ?_⟩
  refine (mul_le_mul (hB _ (by positivity) z hn).1 ht (norm_nonneg _) (mul_nonneg hb hp)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hc

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
