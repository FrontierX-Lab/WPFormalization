import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspAnnulusAway
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceExcision

/-! Cut off a moving section without changing the outer annulus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Slice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E} {f w : E × ℂ → ℝ}

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville.Puncture

variable {σ : E → ℂ}

def mask (σ : E → ℂ) (n : ℕ) (p : E × ℂ) := annulus (n + 1) (p.2 - σ p.1)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem mask_one (hσ : ContinuousAt σ a) (h₀ : σ a = 0) {s r : ℝ} (hs : 0 < s) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) r, z ∉ ball (0 : ℂ) s →
      mask σ n =ᶠ[𝓝 (a, z)] 1 := by
  have hc : IsCompact (closedBall (0 : ℂ) r \ ball (0 : ℂ) s) :=
    (isCompact_closedBall (0 : ℂ) r).diff isOpen_ball
  filter_upwards [annulus_away hc (fun h => h.2 (mem_ball_self hs))] with n hn
  intro z hz h
  have ht : ContinuousAt (fun p : E × ℂ => p.2 - σ p.1) (a, z) :=
    continuousAt_snd.sub (hσ.comp continuousAt_fst)
  have hh : Tendsto (fun p : E × ℂ => p.2 - σ p.1) (𝓝 (a, z)) (𝓝 z) := by
    have t := ht.tendsto
    change Tendsto _ _ (𝓝 (z - σ a)) at t
    rwa [h₀, sub_zero] at t
  exact hh.eventually (hn z ⟨hz, h⟩)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem mask_zero (hσ : ContinuousAt σ a) (h₀ : σ a = 0) (n : ℕ) :
    mask σ n =ᶠ[𝓝 (a, 0)] 0 := by
  have ht : ContinuousAt (fun p : E × ℂ => p.2 - σ p.1) (a, 0) :=
    continuousAt_snd.sub (hσ.comp continuousAt_fst)
  have t := ht.tendsto
  change Tendsto _ _ (𝓝 ((0 : ℂ) - σ a)) at t
  rw [h₀, sub_zero] at t
  exact t.eventually (annulus_zero (a := (n : ℝ) + 1) (by positivity))

end Slice
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
