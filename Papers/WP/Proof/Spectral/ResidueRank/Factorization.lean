import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic

/-! An actual residue matrix factors through its exact column-space rank.
No pole-order or desired estimate is a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators
namespace WP.V5.Stage1.ResidueRank
open Matrix Submodule Module

lemma residue_rank_factorization (n : ℕ) (R : Matrix (Fin n) (Fin n) ℂ) :
    ∃U : Matrix (Fin n) (Fin R.rank) ℂ,∃V : Matrix (Fin R.rank) (Fin n) ℂ,R=U*V := by
  classical
  let S : Submodule ℂ (Fin n→ℂ):=Submodule.span ℂ (Set.range R.col)
  have hr : R.rank=Module.finrank ℂ S := R.rank_eq_finrank_span_cols
  let b : Basis (Fin R.rank) ℂ S:=
    Module.finBasisOfFinrankEq ℂ S hr.symm
  let v (j : Fin n) : S:=⟨R.col j,Submodule.subset_span (Set.mem_range_self j)⟩
  let U : Matrix (Fin n) (Fin R.rank) ℂ:=fun i k=>(b k : Fin n→ℂ) i
  let V : Matrix (Fin R.rank) (Fin n) ℂ:=fun k j=>b.repr (v j) k
  refine ⟨U,V,?_⟩
  ext i j
  have h:=congrArg (fun w : S=>(w : Fin n→ℂ) i) (b.sum_repr (v j))
  change R i j=∑k : Fin R.rank,U i k*V k j
  symm
  simpa only [U,V,v,Matrix.col,Matrix.transpose_apply,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,mul_comm] using h

end WP.V5.Stage1.ResidueRank
