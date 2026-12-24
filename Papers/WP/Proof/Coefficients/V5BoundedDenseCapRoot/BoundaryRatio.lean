import Papers.WP.Proof.Coefficients.V5BoundedDenseCapRoot.DenseIndices
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.BoundedBoundaries

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundedCapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.External
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient
open scoped Topology BigOperators

def criticalBoundaryProduct {c : ℕ} (L : Fin c → ℝ) : ℝ :=
  ∏ i, boundaryFactor y₀ (L i)

/-- Actual same-G root boundary coefficient, normalized by its actual cusp
coefficient and the ORIGINAL critical boundary profile. -/
def boundaryRootRatio (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g c : ℕ) (L : Fin c → ℝ) (j : ℕ) : ℝ :=
  boundaryCoefficient P G g c L j /
    (realCoeff (iteratedDeriv c (Phi P g)) j*criticalBoundaryProduct L)

theorem boundary_root_ratio_exact (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g c : ℕ) (hc : 1 ≤ c) (hg : 2 ≤ g) (L : Fin c → ℝ) (j : ℕ) :
    boundaryRootRatio P G g c L j =
      wpVolume G g (c+j) (WP.Task2.CoefficientsWindows.extendBoundaryLengths (c+j) L) /
        (cuspVolume G g (c+j)*criticalBoundaryProduct L) := by
  have hs : Stable g (c+j) := by unfold Stable; omega
  have hcv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g (c+j) hs (by omega)
  have hden : ((2*Real.pi^2)^(dimension g (c+j))*(j.factorial : ℝ)) ≠ 0 := by positivity
  have hB : criticalBoundaryProduct L ≠ 0 :=
    (zero_lt_one.trans_le (one_le_boundaryFactor_product y₀ L)).ne'
  unfold boundaryRootRatio
  rw [boundaryCoefficient,ite_eq_left hs,cusp_coefficient_geometric P G g c j hs]
  field_simp [hcv.ne',hden,hB]

/-- The full original bounded-boundary theorem supplies the root replacement
at each fixed cap degree, for arbitrary varying root lengths in the whole box.
Only the normal same-G realization and original dense regime are inputs. -/
theorem boundary_root_ratio_tendsto_one (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (q c : ℕ) (hc : 1 ≤ c)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (Ls : ℕ → Fin c → ℝ)
    (hLs : ∀ g i, Ls g i ∈ Icc (0 : ℝ) L0) :
    Tendsto (fun g => boundaryRootRatio P G g c (Ls g) (n g-q)) atTop (𝓝 1) := by
  let N : ℕ → ℕ := fun g => c+(n g-q)
  have hN : DenseGrowth N := by simpa only [N,Nat.add_comm c] using dense_sub_add_nat n hn q c
  have hvol : Tendsto (fun g =>
      wpVolume G g (N g) (WP.Task2.CoefficientsWindows.extendBoundaryLengths (N g) (Ls g)) /
        (cuspVolume G g (N g)*∏ i, boundaryFactor (densityY ((N g : ℝ)/(g : ℝ))) (Ls g i)))
      atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨g0,_hg0,hbound⟩ := WP.V5.CoefficientsVolume.geometric_bounded_boundaries_proof
      P G c hc L0 hL0 (ε/2) (half_pos hε)
    filter_upwards [eventually_ge_atTop g0] with g hg
    rw [Real.dist_eq]
    exact (hbound g hg (N g) (by dsimp [N]; omega) (Ls g) (hLs g)).trans_lt (half_lt_self hε)
  have hprod := hvol.mul (critical_boundary_profile_ratio N hN c L0 Ls hLs)
  simp only [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
  rw [boundary_root_ratio_exact P G g c hc hg (Ls g) (n g-q)]
  have hcv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g (N g)
    (by unfold Stable; dsimp [N]; omega) (by dsimp [N]; omega)
  have hB : (∏ i, boundaryFactor (densityY ((N g : ℝ)/(g : ℝ))) (Ls g i)) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_boundaryFactor_product _ _)).ne'
  have hBc : criticalBoundaryProduct (Ls g) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_boundaryFactor_product y₀ (Ls g))).ne'
  dsimp only [N,criticalBoundaryProduct] at *
  field_simp [hcv.ne',hB,hBc]

end WP.V5.Stage1.BoundedCapRoot
