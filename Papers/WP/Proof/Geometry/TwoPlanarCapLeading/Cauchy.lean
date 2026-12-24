import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Physical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph

lemma cap_low (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (L : ℝ)
    (k : ℕ) (hk : k<2) : boundaryCoefficient P G 0 1 (fun _ => L) k=0 := by
  have hs : ¬Stable 0 (1+k) := by unfold Stable;omega
  simp only [boundaryCoefficient,ite_eq_right hs]

/-- All original k,l through n stay in the double finite box; overflow is
proved zero by the descending factorial before changing to a triangle. -/
lemma cutDensity_triangle (P : PsiTheory) (g n : ℕ) (R : Fin 2→ℝ) :
    cutDensity P g n R=∑k∈Finset.range (n+1),∑l∈Finset.range (n-k+1),
      if 2≤ k ∧ 2≤ l then physicalTerm P g n k l R else 0 := by
  unfold cutDensity
  apply Finset.sum_congr rfl
  intro k hk
  have hsub : Finset.range (n-k+1)⊆Finset.range (n+1) := by
    intro l hl
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hl;omega)
  symm
  apply Finset.sum_subset hsub
  intro l _hl hnot
  have hover : n< k+l := by
    have hh : ¬l< n-k+1 := by simpa only [Finset.mem_range] using hnot
    omega
  split_ifs
  · exact physicalTerm_overflow P g n k l R hover
  · rfl

/-- The WHOLE finite physical allocation density is a literal triple
Cauchy coefficient. Neither k+l=n nor any unstable/overflow term is lost. -/
theorem cutDensity_cauchy (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hg : 2≤ g) (hn : 1≤ n) (R : Fin 2→ℝ) (hR : ∀i,0≤ R i) :
    cutDensity P g n R=
      (n : ℝ)/((2*Real.pi^2)^2*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))*
        PowerSeries.coeff n
          ((boundarySeries P G 0 1 (fun _ => R 0)*boundarySeries P G 0 1 (fun _ => R 1))*
            boundarySeries P G g 2 R) := by
  rw [cutDensity_triangle]
  calc
    _ = ∑k∈Finset.range (n+1),∑l∈Finset.range (n-k+1),
        (n : ℝ)/((2*Real.pi^2)^2*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))*
          (boundaryCoefficient P G 0 1 (fun _ => R 0) k*
            boundaryCoefficient P G 0 1 (fun _ => R 1) l*
              boundaryCoefficient P G g 2 R (n-(k+l))) := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      have hkl : k+l≤ n := by
        have hk' := Finset.mem_range.mp hk
        have hl' := Finset.mem_range.mp hl
        omega
      by_cases hks : 2≤ k
      · by_cases hls : 2≤ l
        · rw [ite_eq_left ⟨hks,hls⟩]
          exact physicalTerm_coefficient P G g n k l hg hn hks hls hkl R hR
        · rw [ite_eq_right (by omega),cap_low P G (R 1) l (by omega)]
          simp only [mul_zero,zero_mul]
      · rw [ite_eq_right (by omega),cap_low P G (R 0) k (by omega)]
        simp only [zero_mul,mul_zero]
    _ = _ := by
      conv_rhs => rw [mul_assoc,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _hl
      simp only [boundarySeries,PowerSeries.coeff_mk]
      rw [show n-(k+l)=n-k-l by omega]
      ring

end WP.V5.Stage1.TwoPlanarCaps
