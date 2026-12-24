import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereVolumeLimit
import Papers.WP.Proof.Volumes.DiagonalChainAlgebra

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.SphereVolume
open Set Filter
open scoped Topology

lemma positive_sequence_bounds (f : ℕ → ℝ) (D : ℝ) (hD : 0 < D)
    (hf : ∀ j, 0 < f j) (hlim : Tendsto f atTop (𝓝 D)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j, c ≤ f j ∧ f j ≤ C := by
  obtain ⟨K,hK⟩ := hlim.bddAbove_range
  obtain ⟨L,hL⟩ := (hlim.inv₀ hD.ne').bddAbove_range
  have hB : 0 < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1 / max L 1,max K 1,by positivity,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro j
  refine ⟨?_,(hK ⟨j,rfl⟩).trans (le_max_left _ _)⟩
  have hh : 1 / f j ≤ max L 1 := by
    simpa only [one_div] using (hL ⟨j,rfl⟩).trans (le_max_left _ _)
  have hm := (div_le_iff₀ (hf j)).mp hh
  exact (div_le_iff₀ hB).mpr (by nlinarith)

lemma planar_all_stable_bounds (P : PsiTheory) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      0 < volumeModel P 0 N ∧ c*sphereLeadingScale N ≤ volumeModel P 0 N ∧
        volumeModel P 0 N ≤ C*sphereLeadingScale N := by
  have hD : 0 < Real.pi^2*WP.V5.Brownian.coefficientConstant*xCritical^2 :=
    mul_pos (mul_pos (by positivity)
      WP.V5.Brownian.BC.CoefficientRoot.coefficientConstant_positive)
      (sq_pos_of_pos WP.Analysis.xCritical_pos_parameter)
  have hv (N : ℕ) (hN : 3 ≤ N) : 0 < volumeModel P 0 N :=
    diagonal_volume_pos_nonempty P 0 N (by omega) (by unfold Stable;omega)
  obtain ⟨c,C,hc,hC,h⟩ := positive_sequence_bounds
    (fun j : ℕ => volumeModel P 0 (j+3)/sphereLeadingScale (j+3)) _ hD
    (fun j => div_pos (hv _ (by omega)) (sphere_scale_pos _)) (planar_volume_ratio_limit P)
  refine ⟨c,C,hc,hC,?_⟩
  intro N hN
  have he : N-3+3=N := by omega
  have hh := h (N-3)
  rw [he] at hh
  exact ⟨hv N hN,(le_div_iff₀ (sphere_scale_pos N)).mp hh.1,
    (div_le_iff₀ (sphere_scale_pos N)).mp hh.2⟩

end WP.V5.DenseGeometry.SphereVolume
