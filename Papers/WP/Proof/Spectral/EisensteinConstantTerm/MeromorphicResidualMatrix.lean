import Mathlib.Analysis.Complex.Basic
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ResidualTestMatrix

/-! Cramer's formula produces a meromorphic solver for the actual finite
matrix of residual tests, wherever its determinant is nonzero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Matrix
open scoped BigOperators Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

theorem residual_det_meromorphicAt {n : ℕ}
    (A : ℂ → Matrix (Fin n) (Fin n) ℂ) (s : ℂ)
    (hA : ∀ i j, MeromorphicAt (fun z => A z i j) s) :
    MeromorphicAt (fun z => (A z).det) s := by
  simp_rw [Matrix.det_apply']
  apply MeromorphicAt.fun_sum
  intro σ _
  apply (MeromorphicAt.const _ s).fun_mul
  exact MeromorphicAt.fun_prod (fun i _ => hA (σ i) i)

theorem residual_det_analyticAt {n : ℕ}
    (A : ℂ → Matrix (Fin n) (Fin n) ℂ) (s : ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun z => A z i j) s) :
    AnalyticAt ℂ (fun z => (A z).det) s := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => hA (σ i) i))

/-- A meromorphic solution of the finite residual equations is determined
by any genuine square test matrix having nonzero determinant. -/
theorem exists_meromorphic_residual_matrix_solver {n : ℕ}
    (A : ℂ → Matrix (Fin n) (Fin n) ℂ) (b : ℂ → Fin n → ℂ)
    (hA : ∀ i j, Meromorphic (fun z => A z i j))
    (hb : ∀ i, Meromorphic (fun z => b z i)) :
    ∃ X : ℂ → Fin n → ℂ,
      (∀ i, Meromorphic (fun z => X z i)) ∧
      ∀ s, (A s).det ≠ 0 → A s *ᵥ X s = b s := by
  let X (s : ℂ) : Fin n → ℂ := (A s).det⁻¹ • (A s).cramer (b s)
  refine ⟨X,?_,?_⟩
  · intro i s
    have hD := residual_det_meromorphicAt A s (fun i j => hA i j s)
    have hNum : MeromorphicAt (fun z => ((A z).updateCol i (b z)).det) s := by
      apply residual_det_meromorphicAt
      intro k l
      simp only [Matrix.updateCol_apply]
      by_cases h : l=i
      · simpa only [h,if_true] using hb k s
      · simpa only [h,if_false] using hA k l s
    change MeromorphicAt (fun z => (A z).det⁻¹ * (A z).cramer (b z) i) s
    simp only [Matrix.cramer_apply]
    exact hD.fun_inv.fun_mul hNum
  · intro s hs
    change A s *ᵥ ((A s).det⁻¹ • (A s).cramer (b s)) = b s
    rw [Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ hs,one_smul]

#print axioms exists_meromorphic_residual_matrix_solver

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
