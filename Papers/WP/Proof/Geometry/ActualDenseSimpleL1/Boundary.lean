import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Volumes
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.BoundedBoundaries
import Papers.WP.Proof.Marked.ExternalBoundaryContinuity

/-! Critical boundary products on the same actual growing root surface.
In particular both independent boundary coordinates of the two-cap
second moment remain physical; neither is identified with the other. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators
universe u v
namespace WP.V5.DenseSimple
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows

theorem shifted_density_top (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) (K q : ℕ) :
    Tendsto (fun i => ((ns i-K+q : ℕ) : ℝ) / (gs i : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _
    (tendsto_atTop_add_const_right _ (-(K : ℝ)) hd)
  filter_upwards [hg.eventually_ge_atTop 1,
    (cusps_tendsto gs ns hg hd).eventually_ge_atTop K] with i hgi hni
  have hgR : (1 : ℝ) ≤ gs i := by exact_mod_cast hgi
  have hK : (K : ℝ) / (gs i : ℝ) ≤ K := div_le_self (Nat.cast_nonneg _) hgR
  rw [Nat.cast_add,Nat.cast_sub hni,add_div,sub_div]
  linarith [div_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    (Nat.cast_nonneg (gs i) : (0 : ℝ) ≤ gs i)]

theorem boundary_relative_dense (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (q : ℕ) (hq : 1 ≤ q) (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hn : ∀ᶠ i in atTop, q ≤ ns i)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (xs : ℕ → Fin q → ℝ)
    (hbox : ∀ i e, xs i e ∈ Icc (0 : ℝ) L0) :
    Tendsto (fun i => wpVolume G (gs i) (ns i) (extendBoundaryLengths (ns i) (xs i)) /
      cuspVolume G (gs i) (ns i) - ∏ e, boundaryFactor y₀ (xs i e)) atTop (𝓝 0) := by
  let A (i : ℕ) := wpVolume G (gs i) (ns i) (extendBoundaryLengths (ns i) (xs i)) /
    (cuspVolume G (gs i) (ns i) *
      ∏ e, boundaryFactor (densityY ((ns i : ℝ) / (gs i : ℝ))) (xs i e))
  let B (i : ℕ) := (∏ e, boundaryFactor (densityY ((ns i : ℝ) / (gs i : ℝ))) (xs i e)) /
    ∏ e, boundaryFactor y₀ (xs i e)
  have hA : Tendsto A atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    obtain ⟨N, _, hb⟩ := WP.V5.CoefficientsVolume.geometric_bounded_boundaries_proof
      P G q hq L0 hL0 (eps/2) (by positivity)
    filter_upwards [hg.eventually_ge_atTop N,hn] with i hgi hni
    exact (hb (gs i) hgi (ns i) hni (xs i) (hbox i)).trans_lt
      (show eps/2 < eps by linarith)
  have hY := (WP.Analysis.densityY_tendsto_critical.comp hd).mono_right nhdsWithin_le_nhds
  have hB : Tendsto B atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    obtain ⟨δ, hδ, hb⟩ := boundaryFactor_product_uniform_relative_continuity q L0
      (eps/2) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp hY δ hδ] with i hi
    have hy := (WP.Analysis.densityY_spec ((ns i : ℝ) / (gs i : ℝ)) (by positivity)).1
    have hh := hb _ ⟨hy.1,hy.2.le⟩ y₀ ⟨y₀_pos.le,le_rfl⟩ (xs i) (hbox i)
      (by simpa only [Real.dist_eq,Function.comp_def] using hi)
    simpa only [B,Real.dist_eq] using hh.trans_lt (show eps/2 < eps by linarith)
  have ht := (hA.mul hB).sub_const 1
  simp only [one_mul,sub_self] at ht
  obtain ⟨C, _, hb⟩ := boundaryFactor_product_uniform_compact_bound q L0
  have hbounded : ∀ᶠ i in atTop, |∏ e, boundaryFactor y₀ (xs i e)| ≤ C := by
    apply Eventually.of_forall
    intro i
    rw [abs_of_pos (Finset.prod_pos (fun e _ => boundaryFactor_pos _ _))]
    exact hb y₀ ⟨y₀_pos.le,le_rfl⟩ (xs i) (hbox i)
  apply (bdd_le_mul_tendsto_zero' C hbounded ht).congr'
  apply Eventually.of_forall
  intro i
  have hpos := (Finset.prod_pos (fun e (_ : e ∈ Finset.univ) =>
    boundaryFactor_pos (densityY ((ns i : ℝ) / (gs i : ℝ))) (xs i e))).ne'
  have hcrit := (Finset.prod_pos (fun e (_ : e ∈ Finset.univ) =>
    boundaryFactor_pos y₀ (xs i e))).ne'
  dsimp only [A,B]
  by_cases hv : cuspVolume G (gs i) (ns i) = 0
  · simp [hv]
  · field_simp

end WP.V5.DenseSimple
