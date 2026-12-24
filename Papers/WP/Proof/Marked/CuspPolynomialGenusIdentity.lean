import Papers.WP.Proof.HigherOrder.ScalarRemainderPairing

/-! The original scalar quotients satisfy the descent identity for every
positive marking count. -/

noncomputable section
namespace WP.HigherOrder
open Set

theorem actual_genus_cusp_cross_identity (P : PsiTheory) (g p : ℕ)
    (hg : 2 ≤ g) (hp : 1 ≤ p) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    genusCorrection P g p Y*cuspCorrection P g p Y =
      genusCorrection P g (p+1) Y*cuspCorrection P (g-1) (p+2) Y := by
  have hw₀ : W P g p Y ≠ 0 :=
    (W_pos P g p hp (by unfold Stable; omega) Y hY).ne'
  have hw₁ : W P g (p+1) Y ≠ 0 :=
    (W_pos P g (p+1) (by omega) (by unfold Stable; omega) Y hY).ne'
  have hw₂ : W P (g-1) ((p+2)+1) Y ≠ 0 :=
    (W_pos P (g-1) ((p+2)+1) (by omega) (by unfold Stable; omega) Y hY).ne'
  have hh : complexity (g-1) (p+2) = complexity g p := by unfold complexity; omega
  have hA := A_ne_zero_closed Y hY
  rw [genusCorrection_of_pos P g p Y (by omega),genusCorrection_of_pos P g (p+1) Y (by omega),
    cuspCorrection,cuspCorrection,hh]
  have he : (p+1)+2=(p+2)+1 := by omega
  rw [he]
  field_simp

end WP.HigherOrder
