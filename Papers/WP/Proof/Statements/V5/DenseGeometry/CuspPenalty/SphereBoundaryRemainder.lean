import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereBoundaryDefinitions
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereBoundaryVolume
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereBoundaryFactor

noncomputable section
universe u v
namespace WP.V5.DenseGeometry
open Set Filter

lemma oneBoundaryLengths_nonneg (N : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∀ i, 0 ≤ oneBoundaryLengths N L i := by
  intro i
  simp only [oneBoundaryLengths]
  split_ifs <;> positivity

lemma oneBoundaryLengths_factor_product (N : ℕ) (hN : 1 ≤ N) (L : ℝ) :
    (∏ i, (if oneBoundaryLengths N L i = 0 then 1 else
      Real.sinh (oneBoundaryLengths N L i / 2) / (oneBoundaryLengths N L i / 2))) =
      boundaryFactor 0 L := by
  classical
  have hi : 0 < N := by omega
  let z : Fin N := ⟨0, hi⟩
  have hprod : (∏ i : Fin N, boundaryFactor 0 (oneBoundaryLengths N L i)) = boundaryFactor 0 L := by
    calc _ = boundaryFactor 0 (oneBoundaryLengths N L z) := by
           apply Finset.prod_eq_single z
           · intro b _ hb
             have hv : b.val ≠ 0 := by intro h; apply hb; exact Fin.ext h
             simp [oneBoundaryLengths, hv, boundaryFactor_zero_length]
           · intro h; exact (h (Finset.mem_univ z)).elim
         _ = _ := by simp [oneBoundaryLengths,z]
  rw [←hprod]
  apply Finset.prod_congr rfl
  intro i _
  exact (boundary_factor_endpoints _).1.symm

/-- Uniform quadratic defect of the old-cusp fraction in (O.1). -/
theorem htsphere_boundary_quadratic_remainder_fixed (P : PsiTheory)
    (G : External.WeilPeterssonGeometry.{u,v} P) (N : ℕ) (hN : 3 ≤ N)
    (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ 1 - External.cuspVolume G 0 N / External.wpVolume G 0 N (oneBoundaryLengths N L) ∧
      1 - External.cuspVolume G 0 N / External.wpVolume G 0 N (oneBoundaryLengths N L) ≤
        (1/16) * L^2 := by
  have hs : Stable 0 N := by unfold Stable; omega
  have h0 := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 N hs (by omega)
  have hv := htsphere_boundary_volume_proved P G N hN (oneBoundaryLengths N L)
    (oneBoundaryLengths_nonneg N L hL)
  rw [oneBoundaryLengths_factor_product N (by omega) L] at hv
  have hV : 0 < External.wpVolume G 0 N (oneBoundaryLengths N L) := h0.trans_le hv.1
  have hS := boundaryFactor_pos 0 L
  have hrecip : 1 / boundaryFactor 0 L ≤ External.cuspVolume G 0 N /
      External.wpVolume G 0 N (oneBoundaryLengths N L) := by
    exact (div_le_div_iff₀ hS hV).mpr (by simpa using hv.2)
  refine ⟨sub_nonneg.mpr ((div_le_one hV).mpr hv.1), ?_⟩
  exact (sub_le_sub_left hrecip 1).trans (SphereBoundary.relative_factor_quadratic L).2

theorem htsphere_boundary_quadratic_remainder_proved (P : PsiTheory)
    (G : External.WeilPeterssonGeometry.{u,v} P) :
    ∀ L₀ : ℝ, 0 ≤ L₀ → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 3 ≤ N → ∀ L ∈ Icc (0 : ℝ) L₀,
        0 ≤ 1 - External.cuspVolume G 0 N /
          External.wpVolume G 0 N (oneBoundaryLengths N L) ∧
        1 - External.cuspVolume G 0 N /
          External.wpVolume G 0 N (oneBoundaryLengths N L) ≤ C * L ^ 2 := by
  intro L₀ _
  exact ⟨1/16, by norm_num, fun N hN L hL =>
    htsphere_boundary_quadratic_remainder_fixed P G N hN L hL.1⟩

end WP.V5.DenseGeometry
