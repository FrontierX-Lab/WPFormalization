import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspMixedMass

/-! Integrability of geodesic curvature against the hyperbolic and model areas. -/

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


variable {p : E × ℂ}
local notation "Z₀" => (ver E 1, ver E Complex.I)

variable (J : E →L[ℝ] E)
local notation "m" x:max y:max => mixed x y (asComplex u)
local notation "b₀" b:max => basePair J b

theorem scale_comparison (hc : CompleteCusp f 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → 0 < radialScale z ∧
      Real.exp (f z) ≤ (radialScale z)⁻¹ ∧ (radialScale z)⁻¹ ≤ 4 * Real.exp (f z) := by
  have ht := scaled_area hc
  suffices ht' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < radialScale z ∧
      Real.exp (f z) ≤ (radialScale z)⁻¹ ∧ (radialScale z)⁻¹ ≤ 4 * Real.exp (f z) from
    eventually_nhdsWithin_iff.mp ht'
  filter_upwards [ht.eventually (lt_mem_nhds (show (1:ℝ)/4 < 1/2 by norm_num)),
    ht.eventually (gt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with z hz hz'
  have hp : 0 < radialScale z :=
    pos_of_mul_pos_left (lt_trans (by norm_num) hz) (Real.exp_pos _).le
  refine ⟨hp, ?_, ?_⟩
  · rw [← one_div, le_div_iff₀ hp, mul_comm]
    exact hz'.le
  rw [← one_div, div_le_iff₀ hp]
  linarith

theorem residual_mass [FiniteDimensional ℝ E] (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ ball a r, CompleteDisk r (fun z => u (y, z))) (b c : E) :
    (∃ t > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * residual J u b c (a, z))
      (ball (0 : ℂ) t)) ∧
    (∃ t > 0, IntegrableOn (fun z => Real.exp (u (a, z)) * residual J u b c (a, z))
      (ball (0 : ℂ) t)) := by
  have hs := scale_comparison (hc a (mem_ball_self hr)).1
  obtain ⟨M, hM, he⟩ := horizontal_bound J hr hu hc b c
  have hM' : ∃ t > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * M) (ball (0 : ℂ) t) := by
    obtain ⟨t, ht, hi⟩ := inverse_scale
    exact ⟨t, ht, hi.mul_const M⟩
  have h : ∃ t > 0, IntegrableOn (fun z => Real.exp (u (a, z)) * residual J u b c (a, z))
      (ball (0 : ℂ) t) := by
    refine dominated_mass (add_mass hM'
      (add_mass (mixed_mass J hr hu hc b) (mixed_mass J hr hu hc c))) ?_
    filter_upwards [closedBall_mem_nhds (0 : ℂ) hr, hs] with z hz hl hn
    have ht := hu _ (mem_closedBall_self hr.le) _ hz hn
    have hp := (continuousAt_const (y := a)).prodMk (continuousAt_id (x := z))
    refine ⟨(ht.self_of_nhds.continuousAt.comp hp).rexp.mul
      ((residual_regular J ht.self_of_nhds b c).continuousAt.comp hp), ?_⟩
    exact (residual_bound J ht b c).trans (add_le_add
      (mul_le_mul (hl hn).2.1 (he z hz hn) (norm_nonneg _) (inv_nonneg.mpr (hl hn).1.le)) le_rfl)
  refine ⟨?_, h⟩
  obtain ⟨t, ht, h⟩ := h
  refine dominated_mass (g := fun z => 4 * ‖Real.exp (u (a,z)) * residual J u b c (a,z)‖)
    ⟨t, ht, h.norm.const_mul 4⟩ ?_
  have hs' : Continuous radialScale := (Real.continuous_mul_log.comp continuous_norm).pow 2
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hr, hs] with z hz hl hn
  have hq := hu _ (mem_closedBall_self hr.le) _ hz hn
  have hp := (continuousAt_const (y := a)).prodMk (continuousAt_id (x := z))
  refine ⟨(hs'.continuousAt.inv₀ (hl hn).1.ne').mul
    ((residual_regular J hq.self_of_nhds b c).continuousAt.comp hp), ?_⟩
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hl hn).1.le),
    Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hl hn).2.2 (norm_nonneg _)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
