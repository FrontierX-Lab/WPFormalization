import Papers.WP.Proof.Volumes.CriticalVolumeUpperProved
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

/-! Exact source upper-envelope clauses for the same WP volumes, including
terminal stable types and the empty boundary vector. -/
noncomputable section
namespace WP.V5.Spectral.RawUpper
open WP WP.External

theorem stable_factorial_scale (g n : ℕ) (hs : Stable g n) :
    (4*Real.pi^2)^(complexity g n-1)*Real.Gamma (complexity g n) =
      (4*Real.pi^2)^(2*g+n-3)*((2*g+n-3).factorial:ℝ) := by
  have hc : complexity g n = (2*g+n-3)+1 := by unfold complexity Stable at *; omega
  rw [hc, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]

/-- First inequality of the printed Huang volume envelope at every stable type. -/
theorem cuspVolume_stable_upper (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ g n : ℕ, Stable g n →
      cuspVolume G g n ≤ U*(4*Real.pi^2)^(2*g+n-3)*((2*g+n-3).factorial:ℝ)/
        Real.sqrt (complexity g n) := by
  obtain ⟨C,hC,h⟩ := shenWu_volume_upper_proof P
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro g n hs
  rw [Geometry.cuspVolume_eq_volumeModel P G g n hs]
  calc
    _ ≤ C*(4*Real.pi^2)^(complexity g n-1)*Real.Gamma (complexity g n)/
        Real.sqrt (complexity g n) := h g n hs
    _ = C*(4*Real.pi^2)^(2*g+n-3)*((2*g+n-3).factorial:ℝ)/
        Real.sqrt (complexity g n) := by
      rw [mul_assoc C, stable_factorial_scale g n hs]
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Third inequality of the source volume envelope, with every physical length
and the empty boundary vector included. No positivity of a closed volume is used. -/
theorem wpVolume_stable_boundary_upper (P : PsiTheory) (G : WeilPeterssonGeometry P)
    (g n : ℕ) (hs : Stable g n) (L : Fin n → ℝ) (hL : ∀i,0≤L i) :
    wpVolume G g n L ≤ cuspVolume G g n * Real.exp ((∑i,L i)/2) := by
  by_cases hn : n = 0
  · subst n
    have hzero : L = fun _ => 0 := by funext i; exact Fin.elim0 i
    simp only [hzero, Finset.univ_eq_empty, Finset.sum_empty, zero_div, Real.exp_zero, mul_one]
    exact le_rfl
  · rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g n L hs hL,
      Geometry.cuspVolume_eq_volumeModel P G g n hs]
    simpa only [mul_comm] using boundaryVolumeModel_stable_upper P g n hs (by omega) L hL

end WP.V5.Spectral.RawUpper
