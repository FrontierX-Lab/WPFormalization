import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspBalance

/-! Lipschitz estimates for inhomogeneous linear equations on punctured disks. -/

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

variable {R : E × ℂ → ℝ}

def Linearized (a : E) (s r : ℝ) (u v R : E × ℂ → ℝ) : Prop :=
  ∀ y ∈ ball a s, ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 →
    leafLap v (y, z) = 4 * Real.exp (u (y, z)) * (v (y, z) + R (y, z))

theorem linear_varies [FiniteDimensional ℝ E] (hr : 0 < r)
    (hu : Varies a s r u) (hv : Regular a s r v) (hl : Limited a s r v)
    (hR : Limited a s r R) (hR' : Varies a s r R) (he : Linearized a s r u v R) :
    Varies a s r v := by
  obtain ⟨M, hm, hm'⟩ := hl.add hR
  obtain ⟨N, _, hn'⟩ := hl
  obtain ⟨A, ha, ha'⟩ := hu
  obtain ⟨B, hb, hb'⟩ := hR'
  obtain ⟨C, hc, hc'⟩ := hv.rim hr
  let L := max C (M * A + B)
  have hd (y : E) (hy : y ∈ K) (z : ℂ) (hz : z ∈ D r) (hn : z ≠ 0) :
      ContDiffAt ℝ ∞ (fun t => v (y, t)) z :=
    (hv _ (ball_subset_closedBall hy) _ hz hn).self_of_nhds.comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have hu' (y : E) (hy : y ∈ K) (w : E) (hw : w ∈ K) (z : ℂ) (hz : z ∈ D r) (hn : z ≠ 0) :
      v (y, z) - v (w, z) ≤ L * ‖y - w‖ := by
    let f := fun t => v (y, t)
    let g := fun t => v (w, t)
    refine punctured_le (f := f - g) (M := N + N) ?_ ?_ ?_ ?_ hz hn
    · exact fun t ht ht' => (hd y hy t ht ht').sub (hd w hw t ht ht')
    · intro t ht ht'
      exact (le_abs_self _).trans <| by
        rw [← Real.norm_eq_abs]
        exact (norm_sub_le _ _).trans (add_le_add (hn' _ hy _ ht ht') (hn' _ hw _ ht ht'))
    · intro t ht
      exact (le_abs_self _).trans <| by
        rw [← Real.norm_eq_abs]
        exact (hc' _ hy _ hw _ ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (norm_nonneg _))
    intro t ht ht' hΔ
    have ht'' := ball_subset_closedBall ht
    have h₁ : ContDiffAt ℝ 2 f t := (hd y hy t ht'' ht').of_le (by simp)
    have h₂ : ContDiffAt ℝ 2 g t := (hd w hw t ht'' ht').of_le (by simp)
    rw [h₁.laplacian_sub h₂] at hΔ
    change leafLap v (y, t) - leafLap v (w, t) ≤ 0 at hΔ
    rw [he _ hy _ ht ht', he _ hw _ ht ht'] at hΔ
    have h₃ := (exp_balance (hm' _ hy _ ht'' ht') (hm' _ hw _ ht'' ht') hΔ).trans
      (mul_le_mul_of_nonneg_left (ha' _ hy _ hw _ ht'' ht') hm)
    have h₄ := hb' _ hw _ hy _ ht'' ht'
    rw [norm_sub_rev w y, Real.norm_eq_abs] at h₄
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    change v (y, t) - v (w, t) ≤ (M * A + B) * ‖y - w‖
    simp only [Pi.add_apply] at h₃
    linarith [le_abs_self (R (w, t) - R (y, t))]
  refine ⟨L, hc.trans (le_max_left _ _), ?_⟩
  intro y hy w hw z hz hn
  rw [Real.norm_eq_abs, abs_le]
  have hh := hu' w hw y hy z hz hn
  rw [norm_sub_rev w y] at hh
  exact ⟨by linarith, hu' y hy w hw z hz hn⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
