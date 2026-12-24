import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLeviControl

/-! Uniform bounds for the value, base variation and vertical energy of the log ratio. -/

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


theorem ratio_bound (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ C, CompleteDisk r (fun z => u (y, z)))
    (hg : ∀ᶠ p in 𝓝 (o), ContDiffAt ℝ ∞ l p)
    (he : ∀ᶠ p in 𝓝 (o), p.2 ≠ 0 → t =ᶠ[𝓝 p] verticalLog u + l) (b : E) (d : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      ‖t (a,z)‖ ≤ A * L z ∧ ‖dir (hor b) t (a,z)‖ ≤ A ∧
      (dir (ver E d) t (a,z))^2 ≤ A * cost z := by
  have ht : Tendsto (fun z => (a,z)) (𝓝 (0 : ℂ)) (𝓝 (o)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun w => l (a,w)) z :=
    (ht.eventually hg).mono fun z hz => hz.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have he' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      t (a,z) = -u (a,z) - 2 * Real.log ‖z‖ + l (a,z) :=
    (ht.eventually he).mono fun z hz hn => (hz hn).self_of_nhds
  obtain ⟨A, ha, hA⟩ := potential_shift (t := fun z => t (a,z))
    (hc a (mem_ball_self hr)).1 hg' he' d
  obtain ⟨M, hm, hM⟩ := first_variation hr hu hc b
  let N := ‖l (o)‖ + 1
  let P := ‖dir (hor b) l (o)‖ + 1
  have hn : 0 < N := by unfold N; positivity
  have hp : 0 < P := by unfold P; positivity
  have hN := (hg.self_of_nhds.continuousAt.norm.tendsto).eventually
    (gt_mem_nhds (show ‖l (o)‖ < N from lt_add_one _))
  have hP := ((smooth_direction hg.self_of_nhds (hor b)).continuousAt.norm.tendsto).eventually
    (gt_mem_nhds (show ‖dir (hor b) l (o)‖ < P from lt_add_one _))
  let B := A + M + N + P + 1
  refine ⟨B, by unfold B; positivity, ?_⟩
  filter_upwards [hA, closedBall_mem_nhds (0 : ℂ) hr, ht.eventually hg, ht.eventually he,
    ht.eventually hN, ht.eventually hP] with z hA' hz hl hh hN' hP' h
  have hs := (hu _ (mem_closedBall_self hr.le) _ hz h).self_of_nhds
  have hv := vertical_smooth hs h
  have hd := (hv.add hl).congr_of_eventuallyEq (hh h)
  refine ⟨?_, ?_, ?_⟩
  · rw [(hh h).self_of_nhds, Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    change ‖verticalLog u (a,z)‖ + ‖l (a,z)‖ ≤ B * (1 + ‖verticalLog u (a,z)‖)
    have h₁ : 1 ≤ B := by dsimp [B]; linarith
    have h₂ : ‖l (a,z)‖ ≤ N := hN'.le
    rw [mul_add, mul_one]
    exact (add_le_add (le_mul_of_one_le_left (norm_nonneg _) h₁)
      (h₂.trans (show N ≤ B by dsimp [B]; linarith))).trans_eq (add_comm _ _)
  · have hsum : dir (hor b) t (a,z) = -baseDir b u (a,z) + dir (hor b) l (a,z) := by
      rw [← vertical_deriv hs h b]
      unfold baseDir dir
      rw [(hh h).fderiv_eq, fderiv_add (hv.differentiableAt (by simp))
        (hl.differentiableAt (by simp))]
      rfl
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    exact (add_le_add (hM _ (mem_ball_self hr) _ hz h) hP'.le).trans
      (show M + P ≤ B by dsimp [B]; linarith)
  rw [← fibre_deriv hd d]
  exact (hA' h).2.trans (mul_le_mul_of_nonneg_right
    (show A ≤ B by dsimp [B]; linarith) (zero_le_one.trans (cost_ge z)))

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
