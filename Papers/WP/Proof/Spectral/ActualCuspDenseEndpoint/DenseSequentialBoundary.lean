import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.BoundedBoundaries
import Papers.WP.Proof.Marked.ExternalBoundaryContinuity
import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedPlanarAllocationLimit

/-! The existing all-density physical bounded-boundary theorem is consumed
at n/g tending to infinity. Moving lengths remain in the original closed
box; no convergence of the lengths is assumed. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar

lemma sequential_critical_boundary_factor_ratio (gs ns : ℕ → ℕ)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (L₀ : ℝ) (Ls : ℕ → ℝ) (hL : ∀ j, Ls j ∈ Icc (0 : ℝ) L₀) :
    Tendsto (fun j => boundaryFactor (densityY ((ns j : ℝ) / (gs j : ℝ))) (Ls j) /
      boundaryFactor y₀ (Ls j)) atTop (𝓝 1) := by
  have hy := (Analysis.densityY_tendsto_critical.comp hd).mono_right nhdsWithin_le_nhds
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  obtain ⟨δ, hδ, hb⟩ := boundaryFactor_product_uniform_relative_continuity 1 L₀
    (eps / 2) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp hy δ hδ] with j hj
  have hY := (Analysis.densityY_spec ((ns j : ℝ) / (gs j : ℝ)) (by positivity)).1
  have h := hb _ ⟨hY.1, hY.2.le⟩ y₀ ⟨y₀_pos.le, le_rfl⟩ (fun _ => Ls j)
    (fun _ => hL j) (by simpa only [Real.dist_eq, Function.comp_apply] using hj)
  simp only [Fin.prod_univ_one] at h
  simpa only [Real.dist_eq] using h.trans_lt (show eps / 2 < eps by linarith)

theorem sequential_boundary_relative_critical (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : ∀ j, 1 ≤ ns j)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (Ls : ℕ → ℝ) (hL : ∀ j, Ls j ∈ Icc (0 : ℝ) L₀) :
    Tendsto (fun j => wpVolume G (gs j) (ns j)
        (extendBoundaryLengths (ns j) (fun _ : Fin 1 => Ls j)) /
      cuspVolume G (gs j) (ns j) - boundaryFactor y₀ (Ls j)) atTop (𝓝 0) := by
  let A (j : ℕ) := wpVolume G (gs j) (ns j)
    (extendBoundaryLengths (ns j) (fun _ : Fin 1 => Ls j)) /
      (cuspVolume G (gs j) (ns j) *
        boundaryFactor (densityY ((ns j : ℝ) / (gs j : ℝ))) (Ls j))
  let B (j : ℕ) := boundaryFactor (densityY ((ns j : ℝ) / (gs j : ℝ))) (Ls j) /
    boundaryFactor y₀ (Ls j)
  have hA : Tendsto A atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    obtain ⟨g₀, _, hb⟩ := WP.V5.CoefficientsVolume.geometric_bounded_boundaries_proof
      P G 1 (by norm_num) L₀ hL₀ (eps / 2) (by positivity)
    filter_upwards [hg.eventually_ge_atTop g₀] with j hj
    have h := hb (gs j) hj (ns j) (hn j) (fun _ => Ls j) (fun _ => hL j)
    simp only [Fin.prod_univ_one] at h
    simpa only [A, Real.dist_eq] using h.trans_lt (show eps / 2 < eps by linarith)
  have hB : Tendsto B atTop (𝓝 1) := sequential_critical_boundary_factor_ratio gs ns hd L₀ Ls hL
  have ht := (hA.mul hB).sub_const 1
  simp only [one_mul, sub_self] at ht
  obtain ⟨C, _, hb⟩ := boundaryFactor_product_uniform_compact_bound 1 L₀
  have hbounded : ∀ᶠ j in atTop, |boundaryFactor y₀ (Ls j)| ≤ C :=
    Eventually.of_forall (fun j => by
      have h := hb y₀ ⟨y₀_pos.le, le_rfl⟩ (fun _ : Fin 1 => Ls j) (fun _ => hL j)
      simpa only [Fin.prod_univ_one, abs_of_pos (boundaryFactor_pos _ _)] using h)
  have hm := bdd_le_mul_tendsto_zero' C hbounded ht
  apply hm.congr'
  exact Eventually.of_forall (fun j => by
    have hbY := (boundaryFactor_pos (densityY ((ns j : ℝ) / (gs j : ℝ))) (Ls j)).ne'
    have hbC := (boundaryFactor_pos y₀ (Ls j)).ne'
    dsimp only [A, B]
    by_cases hv : cuspVolume G (gs j) (ns j) = 0
    · simp [hv]
    · field_simp)

end WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
