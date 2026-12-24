import Papers.WP.Proof.Spectral.Huang.LeadingVolume.BoundaryDegreePolynomialMoments
import Papers.WP.Proof.Marked.LinearProfileFirstOrder

/-! The first error for the actual normalized boundary volume, uniformly in
the number and physical lengths of its boundary components. -/
noncomputable section
universe u v
namespace WP
open Finset WP.External

theorem wpVolume_linear_boundary_first_remainder {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ η B : ℝ, 0 < η ∧ 0 < B ∧ ∀ g p : ℕ, 2 ≤ g → 1 ≤ p →
      (p : ℝ) ≤ η * (g : ℝ) → ∀ L : Fin p → ℝ, (∀ i, 0 ≤ L i) →
      |wpVolume G g p L / cuspVolume G g p - ∏ i, boundaryFactor 0 (L i)| ≤
        B * ((p : ℝ) + 1) / (g : ℝ) * (1 + ∑ i, L i)^2 * Real.exp ((∑ i, L i) / 2) := by
  obtain ⟨η, C, hη, _, hC, hP⟩ := profile_linear_markings_first_order P
  refine ⟨η, 2 * Real.exp 2 * C, hη, by positivity, ?_⟩
  intro g p hg hp hG L hL
  have hs : Stable g p := by unfold Stable; omega
  have hGenus : (g : ℝ) ≤ complexity g p := by
    exact_mod_cast (show g ≤ complexity g p by unfold complexity; omega)
  have hWin := hG.trans (mul_le_mul_of_nonneg_left hGenus hη.le)
  have hPoint (d : Fin p → ℕ) : boundaryProfileLoss P g p L d ≤
      (C * ((p : ℝ) + 1) / (g : ℝ)) *
        ((1 + ∑ i, (d i : ℝ))^2 * boundaryDegreeWeight p L d) := by
    have hBound := (hP g p hp hs hWin 0 ⟨le_rfl, y₀_pos.le⟩
      (List.ofFn d) List.length_ofFn).2.trans (min_le_right _ _)
    rw [List.sum_ofFn, Nat.cast_sum] at hBound
    let D := ∑ i, (d i : ℝ)
    have hD : 0 ≤ D := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hP0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hProd : D * (D + (p : ℝ) + 1) ≤ ((p : ℝ) + 1) * (1 + D)^2 := by
      have h1 : D ≤ 1 + D := by linarith
      have h2 : D + (p : ℝ) + 1 ≤ ((p : ℝ) + 1) * (1 + D) := by
        nlinarith only [mul_nonneg hP0 hD]
      calc
        _ ≤ (1 + D) * (((p : ℝ) + 1) * (1 + D)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = _ := by ring
    have hScale : 1 / (complexity g p : ℝ) ≤ 1 / (g : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (show 0 < g by omega)) hGenus
    have h' : C * D * (D + p + 1) / (complexity g p : ℝ) ≤
        (C * ((p : ℝ) + 1) / (g : ℝ)) * (1 + D)^2 := by
      calc
        _ = (C * (D * (D + p + 1))) * (1 / (complexity g p : ℝ)) := by ring
        _ ≤ (C * (((p : ℝ) + 1) * (1 + D)^2)) * (1 / (g : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hProd hC.le) hScale (by positivity) (by positivity)
        _ = _ := by ring
    unfold boundaryProfileLoss
    exact (mul_le_mul_of_nonneg_right (hBound.trans h') (boundaryDegreeWeight_nonneg p L d)).trans_eq
      (by ring)
  have hS := boundaryProfileLoss_summable P g p (by omega) hp L
  have hM := boundaryDegreeWeight_polynomial_moment p 2 L hL
  have hMaj := hM.1.mul_left (C * ((p : ℝ) + 1) / (g : ℝ))
  have hErr := hS.tsum_le_tsum hPoint hMaj
  rw [tsum_mul_left, boundaryProfileLoss_tsum_eq P g p (by omega) hp L] at hErr
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hs hL,
    Geometry.cuspVolume_eq_volumeModel P G _ _ hs, abs_sub_comm, abs_of_nonneg]
  · refine hErr.trans ((mul_le_mul_of_nonneg_left hM.2 (by positivity)).trans_eq ?_)
    norm_num
    ring
  · rw [← boundaryProfileLoss_tsum_eq P g p (by omega) hp L]
    exact tsum_nonneg fun d => mul_nonneg (sub_nonneg.mpr (profile_zero_bounds P g p
      (by omega) hp d).2) (boundaryDegreeWeight_nonneg p L d)

end WP
