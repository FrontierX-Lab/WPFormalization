import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsBoundary

/-! The stable-genus boundary upper bound follows from the already proved
actual mixed-bracket monotonicity. This also covers g=0, n≥3. -/
noncomputable section
universe u v
namespace WP
open Set

lemma mixedBracket_le_volumeModel_stable (P : PsiTheory) (g n : ℕ)
    (hs : Stable g n) (d : Fin n → ℕ) :
    mixedBracket P g (List.ofFn d) ≤ volumeModel P g n := by
  have h := normalized_le_all_zero P g (List.ofFn d) (by simpa using hs)
    0 ⟨le_rfl,y₀_pos.le⟩
  rw [mixedBracket_eq_scaled_normalized_zero]
  unfold volumeModel
  rw [mixedBracket_eq_scaled_normalized_zero]
  simp only [List.length_ofFn, List.length_replicate] at h ⊢
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma volumeModel_nonneg_nonempty (P : PsiTheory) (g n : ℕ) (hn : 1 ≤ n) :
    0 ≤ volumeModel P g n := by
  unfold volumeModel
  rw [mixedBracket_eq_scaled_normalized_zero]
  apply mul_nonneg (by positivity)
  exact normalized_nonneg_nonempty P g _ (by simpa) 0 ⟨le_rfl,y₀_pos.le⟩

lemma boundaryFactor_zero_product_le_exp (n : ℕ) (L : Fin n → ℝ)
    (hL : ∀i,0≤L i) :
    (∏i,boundaryFactor 0 (L i)) ≤ Real.exp ((∑i,L i)/2) := by
  calc
    _ ≤ ∏i,Real.exp (L i/2) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact (boundaryFactor_pos 0 (L i)).le
      · intro i _
        exact RandomGeometry.pants_boundaryFactor_zero_le_exp (L i) (hL i)
    _ = _ := by rw [← Real.exp_sum, Finset.sum_div]

/-- The upper comparison for every stable type with a nonempty boundary list,
including the formerly missing genus-zero scope. -/
theorem boundaryVolumeModel_stable_upper (P : PsiTheory) (g n : ℕ)
    (hs : Stable g n) (hn : 1 ≤ n) (L : Fin n → ℝ) (hL : ∀i,0≤L i) :
    boundaryVolumeModel P g n L ≤ Real.exp ((∑i,L i)/2)*volumeModel P g n := by
  have hv := volumeModel_nonneg_nonempty P g n hn
  calc
    _ = ∑d∈degreeTuples g n, mixedBracket P g (List.ofFn d)*boundaryDegreeWeight n L d := rfl
    _ ≤ ∑d∈degreeTuples g n, volumeModel P g n*boundaryDegreeWeight n L d := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_right (mixedBracket_le_volumeModel_stable P g n hs d)
        (boundaryDegreeWeight_nonneg n L d)
    _ = volumeModel P g n * ∑d∈degreeTuples g n,boundaryDegreeWeight n L d :=
      (Finset.mul_sum ..).symm
    _ ≤ volumeModel P g n * ∑'d,boundaryDegreeWeight n L d := by
      apply mul_le_mul_of_nonneg_left _ hv
      exact (boundaryDegreeWeight_summable n L).sum_le_tsum _
        (fun d _ => boundaryDegreeWeight_nonneg n L d)
    _ = volumeModel P g n * ∏i,boundaryFactor 0 (L i) := by rw [boundaryDegreeWeight_tsum]
    _ ≤ volumeModel P g n * Real.exp ((∑i,L i)/2) :=
      mul_le_mul_of_nonneg_left (boundaryFactor_zero_product_le_exp n L hL) hv
    _ = _ := mul_comm _ _

/-- The exact original missing genus-zero WP boundary bound, for the same
arbitrary numerical PsiTheory and actual measure-valued geometry interface. -/
theorem wpVolume_genus_zero_boundary_upper_proof (P : PsiTheory)
    (G : External.WeilPeterssonGeometry.{u,v} P) (n : ℕ) (hn : 3 ≤ n)
    (L : Fin n → ℝ) (hL : ∀i,0≤L i) :
    External.wpVolume G 0 n L ≤ Real.exp ((∑i,L i)/2)*External.cuspVolume G 0 n := by
  have hs : Stable 0 n := by unfold Stable; omega
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G 0 n L hs hL,
    Geometry.cuspVolume_eq_volumeModel P G 0 n hs]
  exact boundaryVolumeModel_stable_upper P 0 n hs (by omega) L hL

end WP
