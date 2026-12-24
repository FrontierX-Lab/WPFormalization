import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereBoundaryRemainder

/-! The (O.1) quadratic defect on the actual given boundary index.
Only the length polynomial is used, so no invariance assumption for
a separately reindexed Weil–Petersson measure is required. -/

noncomputable section
set_option autoImplicit false
open Set
universe u v

namespace WP.V5.DenseGeometry

def oneBoundaryLengthsAt {n : ℕ} (j : Fin n) (L : ℝ) (i : Fin n) : ℝ :=
  if i = j then L else 0

theorem one_boundary_lengths_at_nonnegative {n : ℕ} (j : Fin n) {L : ℝ} (hL : 0 ≤ L) :
    ∀ i, 0 ≤ oneBoundaryLengthsAt j L i := by
  intro i
  unfold oneBoundaryLengthsAt
  split_ifs <;> positivity

theorem one_boundary_lengths_at_factor_product {n : ℕ} (j : Fin n) (L : ℝ) :
    (∏ i : Fin n, (if oneBoundaryLengthsAt j L i = 0 then 1 else
      Real.sinh (oneBoundaryLengthsAt j L i / 2) / (oneBoundaryLengthsAt j L i / 2))) =
        boundaryFactor 0 L := by
  have hP : (∏ i : Fin n, boundaryFactor 0 (oneBoundaryLengthsAt j L i)) = boundaryFactor 0 L := by
    rw [Finset.prod_eq_single j]
    · simp [oneBoundaryLengthsAt]
    · intro i _ hi
      simp [oneBoundaryLengthsAt,hi,boundaryFactor_zero_length]
    · exact fun h => (h (Finset.mem_univ j)).elim
  rw [←hP]
  apply Finset.prod_congr rfl
  exact fun i _ => (boundary_factor_endpoints (oneBoundaryLengthsAt j L i)).1.symm

/-- Uniform quadratic remainder on any actual position of the unique
positive boundary, with the original WP mass of that length vector. -/
theorem htsphere_boundary_quadratic_remainder_at (P : WP.PsiTheory)
    (G : WP.External.WeilPeterssonGeometry.{u,v} P) {n : ℕ} (hn : 3 ≤ n)
    (j : Fin n) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ 1-WP.External.cuspVolume G 0 n/WP.External.wpVolume G 0 n (oneBoundaryLengthsAt j L) ∧
    1-WP.External.cuspVolume G 0 n/WP.External.wpVolume G 0 n (oneBoundaryLengthsAt j L) ≤ L^2/16 := by
  have hs : WP.Stable 0 n := by unfold WP.Stable; omega
  have h0 := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 n hs (by omega)
  have hv := htsphere_boundary_volume_proved P G n hn (oneBoundaryLengthsAt j L)
    (one_boundary_lengths_at_nonnegative j hL)
  rw [one_boundary_lengths_at_factor_product] at hv
  have hV : 0 < WP.External.wpVolume G 0 n (oneBoundaryLengthsAt j L) := h0.trans_le hv.1
  have hrecip : 1 / boundaryFactor 0 L ≤
      WP.External.cuspVolume G 0 n / WP.External.wpVolume G 0 n (oneBoundaryLengthsAt j L) :=
    (div_le_div_iff₀ (boundaryFactor_pos 0 L) hV).mpr (by simpa using hv.2)
  exact ⟨sub_nonneg.mpr ((div_le_one hV).mpr hv.1), (sub_le_sub_left hrecip 1).trans
    ((SphereBoundary.relative_factor_quadratic L).2.trans_eq (by ring))⟩

end WP.V5.DenseGeometry
