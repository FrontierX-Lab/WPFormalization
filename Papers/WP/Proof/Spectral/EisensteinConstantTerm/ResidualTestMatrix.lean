import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Meromorphic.Basic

/-! A finite family separated by all tests can already be separated by a
square matrix of those same tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Matrix
open scoped BigOperators Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

private theorem row_functional_coordinates {n : ℕ} (L : Module.Dual ℂ (Fin n → ℂ))
    (a : Fin n → ℂ) : L a = a ⬝ᵥ (fun i => L (Pi.single i 1)) := by
  have ha : (∑ i : Fin n, a i • Pi.single i (1:ℂ)) = a := by
    ext i
    rw [Finset.sum_apply]
    simp [Pi.smul_apply,Pi.single_apply]
  conv_lhs => rw [←ha]
  simp [dotProduct,map_sum]

/-- A finite collection of actual tests captures injectivity against all
available tests, including the case of zero columns. -/
theorem exists_nonsingular_residual_test_matrix {T : Type*} {n : ℕ}
    (R : T → Fin n → ℂ)
    (hR : ∀ b : Fin n → ℂ, (∀ t, R t ⬝ᵥ b = 0) → b=0) :
    ∃ t : Fin n → T, Matrix.det (fun i j => R (t i) j : Matrix (Fin n) (Fin n) ℂ) ≠ 0 := by
  let W := Submodule.span ℂ (range R)
  have hW : W=⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply W.dualAnnihilator.eq_bot_iff.mpr
    intro L hL
    let b (i : Fin n) := L (Pi.single i 1)
    have hb : b=0 := hR b fun t => by
      rw [←row_functional_coordinates]
      exact (W.mem_dualAnnihilator L).mp hL _ (Submodule.subset_span (mem_range_self t))
    apply LinearMap.ext
    intro a
    change L a=0
    rw [row_functional_coordinates]
    change a ⬝ᵥ b=0
    simp [hb]
  obtain ⟨q,hq,hSpan,hIndep⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range R)
  have hCard : Module.finrank ℂ (Fin n → ℂ)=n := by simp
  change W=⊤ at hW
  have hDim : Module.finrank ℂ W=n := by
    rw [hW,finrank_top]
    exact hCard
  let e := finCongr hDim.symm
  have hq' (i : Fin n) := hq (e i)
  choose t ht using hq'
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j => R (t i) j
  have hRows : LinearIndependent ℂ A.row := by
    have hEq : A.row = q ∘ e := by funext i; exact ht i
    rw [hEq]
    exact hIndep.comp e e.injective
  exact ⟨t,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hRows))⟩

#print axioms exists_nonsingular_residual_test_matrix

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
