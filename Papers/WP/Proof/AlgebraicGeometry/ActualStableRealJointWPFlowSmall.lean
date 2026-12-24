import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowCompact

/-! An identity perturbation supported in a compact subset of the unit disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open MeasureTheory
local notation "𝔻₀" => ball (0 : ℂ) 1
variable {x : E} {H : E → ℂ → ℂ} {S T : Set ℂ}


variable [NormedSpace ℝ E]
variable {g : E → ℂ → ℂ}

theorem small_derivative (ht : IsCompact T)
    (hc : ∀ t ∈ T, ContDiffAt ℝ 1 (Function.uncurry g) (x, t))
    (h₀ : g x = 0) (hs : ∀ y t, t ∉ T → g y t = 0) :
    ∀ᶠ y in 𝓝 x, LipschitzWith (1/2) (g y) := by
  let k : ℝ≥0 := 1 / 2
  have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ T, DifferentiableAt ℝ (g y) z ∧
      ‖fderiv ℝ (g y) z‖ < (k : ℝ) := by
    apply ht.eventually_forall_of_forall_eventually
    intro z hz
    have ha : ContDiffAt ℝ 1 (Function.uncurry (fun q : E × ℂ => g q.1)) ((x, z), z) :=
      (hc z hz).comp ((x, z), z) (g := Function.uncurry g)
        (f := fun q : (E × ℂ) × ℂ => (q.1.1, q.2))
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hh : ContinuousAt (fun q : E × ℂ => fderiv ℝ (g q.1) q.2) (x, z) :=
      (ha.fderiv (g := Prod.snd) (m := 0) contDiffAt_snd (by simp)).continuousAt
    have hn : ‖fderiv ℝ (g x) z‖ < (k : ℝ) := by
      rw [h₀]; norm_num [k]
    filter_upwards [hh.norm.eventually (gt_mem_nhds hn),
      (hc z hz).eventually (by simp)] with q hq hq'
    exact ⟨(hq'.differentiableAt one_ne_zero).comp q.2
      (f := fun u => (q.1, u)) ((differentiableAt_const _).prodMk differentiableAt_id), hq⟩
  filter_upwards [h] with y hy
  have hh (z) : DifferentiableAt ℝ (g y) z ∧ ‖fderiv ℝ (g y) z‖ < (k : ℝ) := by
    by_cases hz : z ∈ T
    · exact hy z hz
    have he : g y =ᶠ[𝓝 z] (fun _ => 0) :=
      (ht.isClosed.isOpen_compl.eventually_mem hz).mono (fun t ht => hs y t ht)
    refine ⟨(differentiableAt_const _).congr_of_eventuallyEq he, ?_⟩
    rw [he.fderiv_eq]; norm_num [k]
  exact lipschitzWith_of_nnnorm_fderiv_le (fun z => (hh z).1) (fun z => (hh z).2.le)

end WP.Analysis.PlanarRegularity.Beltrami
