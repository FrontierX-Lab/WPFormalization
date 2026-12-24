import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order.Compact

noncomputable section
open Set Metric Topology

namespace WP.Geometry.PlanarRays

/-- A genuine compact set with an interior center has an attained farthest ray point in
every actual nonzero direction, and that point lies on its true frontier. -/
theorem exists_positive_ray_frontier (S : Set ℂ) (hS : IsCompact S) (c : ℂ)
    (hc : c ∈ interior S) (w : ℂ) (hw : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ c + r • w ∈ frontier S ∧
      ∀ t : ℝ, c + t • w ∈ S → t ≤ r := by
  let u : ℂ := ‖w‖⁻¹ • w
  have hnorm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let σ : ℝ → ℂ := fun t => c + t • u
  have hiso : Isometry σ := by
    apply Isometry.of_dist_eq
    intro s t
    simp only [σ, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hnorm, mul_one]
  let K : Set ℝ := σ ⁻¹' S
  have hK : IsCompact K := hiso.isClosedEmbedding.isCompact_preimage hS
  have hzero : 0 ∈ K := by
    simpa only [K, σ, mem_preimage, zero_smul, add_zero] using interior_subset hc
  have hN : K ∈ 𝓝 0 := by
    have hcs : S ∈ 𝓝 (σ 0) := by
      simpa only [σ, zero_smul, add_zero] using mem_interior_iff_mem_nhds.mp hc
    exact hiso.continuous.continuousAt hcs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hhalf : ε / 2 ∈ K := hball (by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε / 2)]
    linarith)
  obtain ⟨R, hR, hmax⟩ := hK.exists_isMaxOn ⟨0, hzero⟩ continuous_id.continuousOn
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity : 0 < ε / 2) (hmax hhalf)
  have hfront : σ R ∈ frontier S := by
    have hRS : σ R ∈ S := hR
    apply (mem_frontier_iff_notMem_interior hRS).mpr
    intro hInt
    have hNR : K ∈ 𝓝 R := hiso.continuous.continuousAt (mem_interior_iff_mem_nhds.mp hInt)
    obtain ⟨δ, hδ, hballR⟩ := Metric.mem_nhds_iff.mp hNR
    have hplus : R + δ / 2 ∈ K := hballR (by
      rw [mem_ball, Real.dist_eq]
      have heq : R + δ / 2 - R = δ / 2 := by ring
      rw [heq, abs_of_pos (by positivity : 0 < δ / 2)]
      linarith)
    have hh : R + δ / 2 ≤ R := hmax hplus
    linarith
  refine ⟨R / ‖w‖, div_pos hRpos (norm_pos_iff.mpr hw), ?_, ?_⟩
  · simpa only [σ, u, smul_smul, div_eq_mul_inv] using hfront
  · intro t ht
    have htK : t * ‖w‖ ∈ K := by
      change c + (t * ‖w‖) • u ∈ S
      dsimp only [u]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), mul_one]
      exact ht
    exact (le_div_iff₀ (norm_pos_iff.mpr hw)).mpr (hmax htK)

end WP.Geometry.PlanarRays
