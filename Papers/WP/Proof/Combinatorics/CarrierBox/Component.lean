import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.BoundaryMajorant

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.CarrierBox
open Set WP.External
open scoped BigOperators

/-- Absolute actual-volume box upper bound, including the closed case.
No strict closed-volume positivity or additional kappa input is needed. -/
theorem actual_volume_box_upper (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hs : Stable g n) (L0 : ℝ)
    (L : Fin n → ℝ) (hL : ∀ i, L i ∈ Icc (0 : ℝ) L0) :
    0 ≤ wpVolume G g n L ∧
      wpVolume G g n L ≤ Real.exp ((n : ℝ)*L0/2)*cuspVolume G g n := by
  have hnn : 0 ≤ wpVolume G g n L := by unfold wpVolume; positivity
  refine ⟨hnn,?_⟩
  by_cases hn : n=0
  · subst n
    have he : wpVolume G g 0 L=cuspVolume G g 0 := by
      unfold cuspVolume
      congr 1
      funext i
      exact Fin.elim0 i
    simp only [Nat.cast_zero,zero_mul,zero_div,Real.exp_zero,one_mul,he,le_refl]
  · have hn1 : 1 ≤ n := by omega
    have hpos := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs hn1
    have hb := WP.V5.CoefficientsVolume.Continuation.geometric_boundary_majorant_nonempty
      P G g n hs hn1 L (fun i => (hL i).1)
    have hu := (div_le_iff₀ hpos).mp hb.2.2
    have hsum : (∑ i, L i) ≤ (n : ℝ)*L0 := by
      calc
        _ ≤ ∑ _i : Fin n, L0 := Finset.sum_le_sum (fun i _ => (hL i).2)
        _ = _ := by simp
    have he : Real.exp ((∑ i, L i)/2) ≤ Real.exp ((n : ℝ)*L0/2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact hu.trans (mul_le_mul_of_nonneg_right he hpos.le)

end WP.V5.Stage1.CarrierBox
