import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLaplacian
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspOuterMaximum

/-! Bounded subsolutions have no hidden positive maximum at a deleted point. -/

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

theorem punctured_le {B M : ℝ}
    (hs : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (hb : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → f z ≤ M)
    (ho : ∀ z ∈ sphere (0 : ℂ) r, f z ≤ B)
    (hi : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → Δ f z ≤ 0 → f z ≤ B)
    (hx : x ∈ closedBall (0 : ℂ) r) (hn : x ≠ 0) : f x ≤ B := by
  let l : ℂ → ℝ := fun z => Real.log ‖z‖
  have hd (z : ℂ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ l z := by
    have h : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_id.norm ℝ hz
    exact h.log (norm_ne_zero_iff.mpr hz)
  have hk (ε : ℝ) (he : 0 < ε) : f x + ε * l x ≤ B + ε * Real.log r := by
    let g := f + ε • l
    have hg (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) (hu : z ≠ 0) :
        ContDiffAt ℝ ∞ g z := (hs z hz hu).add (contDiffAt_const.smul (hd z hu))
    apply outer_max (f := g) (fun z hz hu => (hg z hz hu).continuousAt) _ _ _ hx hn
    · intro z hz
      have hz' := mem_sphere_zero_iff_norm.mp hz
      change f z + ε * Real.log ‖z‖ ≤ _
      rw [hz']
      exact add_le_add_left (ho _ hz) _
    · intro z hz hu hm
      have hc : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ g y := by
        filter_upwards [isOpen_ball.eventually_mem hz, eventually_ne_nhds hu] with y hy hy'
        exact hg _ (ball_subset_closedBall hy) hy'
      have hp : HarmonicAt (ε • l) z :=
        (AnalyticAt.harmonicAt_log_norm (f := id) analyticAt_id hu).const_smul
      have h := laplace_max hc hm
      rw [show g = _ from rfl,
        (hs z (ball_subset_closedBall hz) hu).of_le (by simp : (2 : ℕ∞ω) ≤ ∞) |>.laplacian_add hp.1,
        hp.2.self_of_nhds, Pi.zero_apply, add_zero] at h
      have ht := Real.log_le_log (norm_pos_iff.mpr hu) (mem_ball_zero_iff.mp hz).le
      exact add_le_add (hi _ hz hu h) (mul_le_mul_of_nonneg_left ht he.le)
    · have ht : Tendsto l (𝓝[≠] 0) atBot :=
        Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
      have hr := (norm_pos_iff.mpr hn).trans_le (mem_closedBall_zero_iff.mp hx)
      filter_upwards [ht.eventually (eventually_le_atBot ((B + ε * Real.log r - M) / ε)),
        mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hr),
        self_mem_nhdsWithin] with z hz hz' hz''
      change f z + ε * l z ≤ _
      linarith [hb z hz' hz'', (le_div_iff₀ he).mp hz]
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using le_of_tendsto_of_tendsto (tendsto_const_nhds.add (ht.mul_const (l x)))
    (tendsto_const_nhds.add (ht.mul_const (Real.log r)))
    (Eventually.mono self_mem_nhdsWithin fun ε he => hk ε he)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
