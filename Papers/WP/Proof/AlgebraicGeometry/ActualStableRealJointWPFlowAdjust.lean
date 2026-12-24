import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowHome
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowTaper

/-! A compactly supported change of source coordinates on each nearby disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open MeasureTheory
local notation "𝔻₀" => ball (0 : ℂ) 1
variable {x : E} {H : E → ℂ → ℂ} {S T : Set ℂ}


variable {a : ℂ} {r : ℝ} {f : E → ℂ → ℂ}

theorem support_invariant {e : ℂ ≃ₜ ℂ} (h : ∀ z ∉ T, e z = z) (z : ℂ) :
    z ∈ T ↔ e z ∈ T := by
  constructor
  · intro hz
    by_contra ho
    exact ho ((e.injective (h _ ho)).symm ▸ hz)
  · intro hz
    by_contra ho
    exact ho ((h z ho) ▸ hz)

def adjustmentSupport (a : ℂ) (r : ℝ) := closedBall a (r / 4)

theorem adjust (hr : 0 < r)
    (hc : ∀ t ∈ closedBall a r, ContDiffAt ℝ 1 (Function.uncurry f) (x, t))
    (h₀ : ∀ t ∈ closedBall a r, f x t = t) :
    ∃ (χ : ℂ → ℂ) (J : E → ℂ ≃ₜ ℂ), ContDiff ℝ ∞ χ ∧ (∀ᶠ z in 𝓝 a, χ z = 0) ∧
      ∀ᶠ y in 𝓝 x, (∀ z ∉ adjustmentSupport a r, J y z = z) ∧
        ∀ z ∈ ball a (r / 2), f y (J y z) = taper χ f y z := by
  let A : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let B : ContDiffBump a := ⟨r / 8, r / 4, by linarith, by linarith⟩
  let ψ := fun z => (A z : ℂ)
  let χ := fun z => 1 - (B z : ℂ)
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp A.contDiff
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub (Complex.ofRealCLM.contDiff.comp B.contDiff)
  let g := taper ψ f
  let g' := taper χ g
  have hg (z) (hz : z ∈ closedBall a r) : ContDiffAt ℝ 1 (Function.uncurry g) (x, z) :=
    taper_smooth hψ (hc _ hz)
  have ht (z) (hz : z ∈ ball a (r / 2)) (y) : g y z = f y z := by
    have he : A z = 1 := A.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [g, taper, ψ, he]
  have hs (y z) (hz : z ∉ closedBall a r) : g y z = z := by
    have he : A z = 0 := A.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hz)).le
    simp [g, taper, ψ, he]
  have hg₀ (z) : g x z = z := by
    by_cases hz : z ∈ closedBall a r
    · simp [g, taper, h₀ z hz]
    exact hs _ _ hz
  obtain ⟨e, he⟩ := compact_homeomorphism g (isCompact_closedBall a r) hg hg₀ hs
  obtain ⟨u, hu⟩ := compact_homeomorphism g' (isCompact_closedBall a r)
    (fun z hz => taper_smooth hχ (hg _ hz)) (fun z => by simp [g', taper, hg₀])
    (fun y z hz => by simp [g', taper, hs y z hz])
  let J := fun y => (u y).trans (e y).symm
  refine ⟨χ, J, hχ, ?_, ?_⟩
  · filter_upwards [closedBall_mem_nhds a B.rIn_pos] with z hz
    simp [χ, B.one_of_mem_closedBall hz]
  filter_upwards [he, hu] with y hy hy'
  have hJ (z) : g y (J y z) = g' y z := by
    rw [← hy.1, ← hy'.1]; exact (e y).apply_symm_apply _
  have hi (z) (hz : z ∉ adjustmentSupport a r) : J y z = z := by
    have hB : B z = 0 := B.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hz)).le
    apply (e y).injective
    rw [hy.1, hJ, hy.1]
    simp [g', taper, χ, hB]
  refine ⟨hi, ?_⟩
  intro z hz
  have hh : J y z ∈ ball a (r / 2) := by
    by_cases hw : z ∈ adjustmentSupport a r
    · exact closedBall_subset_ball (by linarith : r / 4 < r / 2)
        ((support_invariant hi z).mp hw)
    rwa [hi z hw]
  rw [← ht _ hh, hJ]
  simp only [g', taper, ht z hz]

end WP.Analysis.PlanarRegularity.Beltrami
