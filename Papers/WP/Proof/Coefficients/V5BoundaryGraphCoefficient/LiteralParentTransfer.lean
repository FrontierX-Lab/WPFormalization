import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LengthBox
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.ParentSaddle

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open Set WP.External RandomGeometry
open scoped BigOperators

/-- Direct application at the actual parent saddle. Neither the saddle nor
its coefficient is an independently supplied numerical function. -/
theorem literal_parent_boundary_transfer (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (b : ℕ) (p : Fin b → ℕ)
    (hp : ∀ i, 1 ≤ p i) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      ∀ (g d a₀ n : ℕ) (L : ∀ i, Fin (p i) → ℝ) (A : Finset (Fin b → ℕ)),
      (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) → (∀ a ∈ A, ∑ i, a i = g - d) →
      2*d + b + 16 ≤ g → a₀ ≤ n → M ≤ min (2*(g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) →
      let x := primitiveSaddleX g n
      x ∈ Ioo (0 : ℝ) xCritical ∧
        PowerSeries.coeff (n - a₀) (allocatedBoundarySeries P G p L A) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤
          C * x^((a₀ : ℤ) - 1) * (allocatedBoundaryValue P G p L A x / markedF P g 1 x) := by
  obtain ⟨C,M,hC,hM,hbound⟩ := boundary_graph_coefficient_transfer_box P G b p hp L₀ hL₀
  refine ⟨C,M,hC,hM,?_⟩
  intro g d a₀ n L A hL hA hg ha₀ hsize
  have hg1 : 1 ≤ g := by omega
  have hm : 0 < ((n - 1 : ℕ) : ℝ) := hM.trans_le (hsize.trans (min_le_right _ _))
  have hn : 2 ≤ n := by
    have hnm : 0 < n - 1 := by exact_mod_cast hm
    omega
  have hs := literal_parent_saddle_spec g n hg1 hn
  refine ⟨hs.1,?_⟩
  apply hbound g d a₀ n L A hL hA hg ha₀ ?_ _ hs.1 hs.2
  simpa only [primitive_complexity g hg1] using hsize

end WP.V5.Stage1.BoundaryGraph
