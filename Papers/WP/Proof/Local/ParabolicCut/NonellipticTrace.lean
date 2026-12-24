import Papers.WP.Proof.Local.ParabolicCut.Nonaxial

/-! Exact ordinary abs-trace lower bound on an arbitrary actual discrete
TF PSL subgroup, INCLUDING its identity class. The identity's SL lifts are
central scalar matrices; Mathlib fixes both signs, rather than pretending
that the full SL preimage acts freely. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ParabolicCut
open WP.V5.Local WP.V5.Local.Representation

theorem abs_trace_ge_two (Gamma : Subgroup PSL2) [DiscreteTopology Gamma]
    (hTF : TorsionFree Gamma) (A : SL(2, ℝ))
    (hA : (QuotientGroup.mk A : PSL2) ∈ Gamma) : 2 ≤ |Matrix.trace A.val| := by
  let : IsCancelSMul Gamma ℍ := UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma hTF
  by_contra hlt
  obtain ⟨z, hz⟩ := WP.Geometry.HyperbolicModel.Axial.AxisClassification.exists_fixedPoint_of_abs_trace_lt_two
    A (lt_of_not_ge hlt)
  let g : Gamma := ⟨QuotientGroup.mk A, hA⟩
  have hg : g = 1 := IsCancelSMul.eq_one_of_smul (show g • z = z from hz)
  have hmk : (QuotientGroup.mk A : PSL2) = 1 := congrArg (fun b : Gamma => (b : PSL2)) hg
  have hcent : A ∈ Subgroup.center SL(2, ℝ) := (QuotientGroup.eq_one_iff A).1 hmk
  obtain ⟨r, hr, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hcent
  have hr' : r ^ 2 = 1 := by simpa using hr
  have hrs : r = 1 ∨ r = -1 := sq_eq_one_iff.mp hr'
  have ht : |Matrix.trace A.val| = 2 := by
    rw [← hscalar]
    rcases hrs with rfl | rfl <;> norm_num [Matrix.trace_fin_two, Matrix.scalar]
  exact (not_lt_of_ge ht.ge) (lt_of_not_ge hlt)

end WP.V5.Local.ParabolicCut
