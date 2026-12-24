import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspCommute

/-! The differentiated Liouville equation and the recursion for its source. -/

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

variable {p : E × ℂ} {R : E × ℂ → ℝ}

theorem area_base (hu : ContDiffAt ℝ ∞ u p) (b : E) :
    baseDir b (fun q => 4 * Real.exp (u q)) p =
      4 * Real.exp (u p) * baseDir b u p := by
  have hd := (hu.differentiableAt (by simp)).hasFDerivAt.exp.const_mul 4
  simp [baseDir, dir, hd.fderiv, mul_assoc]

theorem area_linear (hu : ContDiffAt ℝ ∞ u p) (hv : ContDiffAt ℝ ∞ v p)
    (hR : ContDiffAt ℝ ∞ R p) (b : E) :
    baseDir b (fun q => 4 * Real.exp (u q) * (v q + R q)) p =
      4 * Real.exp (u p) * (baseDir b v p + (baseDir b R + baseDir b u * (v + R)) p) := by
  have h₁ := (hu.differentiableAt (by simp)).hasFDerivAt.exp.const_mul 4
  have h₂ := (hv.differentiableAt (by simp)).hasFDerivAt
  have h₃ := (hR.differentiableAt (by simp)).hasFDerivAt
  have hd := h₁.mul (h₂.add h₃)
  change baseDir b ((fun q => 4 * Real.exp (u q)) * (v + R)) p = _
  simp [baseDir, dir, hd.fderiv]
  ring

omit [NormedSpace ℝ E] in
theorem open_leaf {y : E} {z : ℂ} (hy : y ∈ K) (hz : z ∈ ball (0 : ℂ) r) (hn : z ≠ 0) :
    ∀ᶠ p in 𝓝 (y, z), p.1 ∈ K ∧ p.2 ∈ ball (0 : ℂ) r ∧ p.2 ≠ 0 :=
  ((continuous_fst.tendsto (y, z)).eventually (isOpen_ball.eventually_mem hy)).and
    ((continuous_snd.tendsto (y, z)).eventually
      ((isOpen_ball.eventually_mem hz).and (eventually_ne_nhds hn)))

theorem Linearized.base (he : Linearized a s r u v R) (hu : Regular a s r u)
    (hv : Regular a s r v) (hR : Regular a s r R) (b : E) :
    Linearized a s r u (baseDir b v) (baseDir b R + baseDir b u * (v + R)) := by
  intro y hy z hz hn
  have hy' := ball_subset_closedBall hy
  have hz' := ball_subset_closedBall hz
  have hs := hv y hy' z hz' hn
  have hg : leafLap v =ᶠ[𝓝 (y, z)] fun q => 4 * Real.exp (u q) * (v q + R q) :=
    (open_leaf hy hz hn).mono fun _ h => he _ h.1 _ h.2.1 h.2.2
  rw [commute_lap hs, ← area_linear (hu y hy' z hz' hn).self_of_nhds hs.self_of_nhds
    (hR y hy' z hz' hn).self_of_nhds]
  exact congrArg (fun f : (E × ℂ) →L[ℝ] ℝ => f (b, 0)) (hg.fderiv_eq (𝕜 := ℝ))

theorem complete_linearized (hu : Regular a s r u)
    (hc : ∀ y ∈ K, CompleteDisk r (fun z => u (y, z))) (b : E) :
    Linearized a s r u (baseDir b u) 0 := by
  intro y hy z hz hn
  have hs := hu y (ball_subset_closedBall hy) z (ball_subset_closedBall hz) hn
  have hg : leafLap u =ᶠ[𝓝 (y, z)] fun q => 4 * Real.exp (u q) :=
    (open_leaf hy hz hn).mono fun _ h => ((hc _ h.1).2 _ (ball_subset_closedBall h.2.1) h.2.2).2
  rw [commute_lap hs, Pi.zero_apply, add_zero, ← area_base hs.self_of_nhds]
  exact congrArg (fun f : (E × ℂ) →L[ℝ] ℝ => f (b, 0)) (hg.fderiv_eq (𝕜 := ℝ))

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
