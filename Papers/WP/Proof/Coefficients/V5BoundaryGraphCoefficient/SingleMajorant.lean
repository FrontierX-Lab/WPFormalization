import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Definitions
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.ActualFactors
import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.BoundaryMajorant
import Papers.WP.Proof.Volumes.FixedGenusNormalization

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open Set WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.GraphCoefficient
open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation
open scoped BigOperators

lemma cusp_coefficient_unstable (P : PsiTheory) (g p j : ℕ)
    (hs : ¬ Stable g (p + j)) : realCoeff (iteratedDeriv p (Phi P g)) j = 0 := by
  rw [marked_coefficient_eq]
  have hs' : ¬ Stable g (j + p) := by simpa only [Nat.add_comm] using hs
  simp [shifted,List.length_replicate,hs']

lemma cusp_coefficient_geometric (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p j : ℕ) (hs : Stable g (p + j)) :
    realCoeff (iteratedDeriv p (Phi P g)) j =
      cuspVolume G g (p + j) / ((2*Real.pi^2)^(dimension g (p + j)) * (j.factorial : ℝ)) := by
  rw [WP.FixedGenus.derivative_coefficient_volume,Nat.add_comm j p,
    Geometry.cuspVolume_eq_volumeModel P G g (p + j) hs]

lemma boundary_coefficient_sandwich (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (hp : 1 ≤ p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (j : ℕ) :
    0 ≤ boundaryCoefficient P G g p L j ∧
    realCoeff (iteratedDeriv p (Phi P g)) j ≤ boundaryCoefficient P G g p L j ∧
    boundaryCoefficient P G g p L j ≤ boundaryBudget L * realCoeff (iteratedDeriv p (Phi P g)) j := by
  by_cases hs : Stable g (p + j)
  · have hn : 1 ≤ p + j := by omega
    have hvol := geometric_boundary_majorant_nonempty P G g (p + j) hs hn
      (extendBoundaryLengths (p + j) L) (extended_lengths_nonnegative p (p + j) L hL)
    have hc := actual_cusp_volume_positive P G g (p + j) hs hn
    have hsum : (∑ i, extendBoundaryLengths (p + j) L i) = ∑ i, L i := by
      rw [extended_lengths_append]
      simp [Fin.sum_univ_add]
    rw [hsum] at hvol
    rw [boundaryCoefficient,ite_eq_left hs,cusp_coefficient_geometric P G g p j hs]
    have hden : 0 < (2*Real.pi^2)^(dimension g (p + j)) * (j.factorial : ℝ) := by positivity
    have hlo : cuspVolume G g (p + j) ≤ wpVolume G g (p + j) (extendBoundaryLengths (p + j) L) :=
      by simpa only [one_mul] using (le_div_iff₀ hc).mp hvol.1
    have hup := (div_le_iff₀ hc).mp hvol.2.2
    refine ⟨div_nonneg (by unfold wpVolume;positivity) hden.le,
      div_le_div_of_nonneg_right hlo hden.le,?_⟩
    simpa only [boundaryBudget,mul_div_assoc] using div_le_div_of_nonneg_right hup hden.le
  · rw [boundaryCoefficient,ite_eq_right hs,cusp_coefficient_unstable P g p j hs]
    simp only [le_refl,mul_zero,and_self]

end WP.V5.Stage1.BoundaryGraph
