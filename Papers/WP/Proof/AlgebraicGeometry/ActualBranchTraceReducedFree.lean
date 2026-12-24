import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceValuationFree
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationKernelProjection
/-! Free bases lifting across a valuation fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace


variable {R B : Type} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [Algebra.HasGoingDown R B] [IsReduced B]

theorem reduced_torsion_free : Module.IsTorsionFree R B := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro r b he
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  apply IsNilpotent.eq_zero
  change b ∈ nilradical B
  rw [nilradical_eq_sInf, Ideal.mem_sInf]
  intro Q hQ
  let _ : Q.IsPrime := hQ
  obtain ⟨P,hP,hp,ho⟩ := Ideal.exists_ideal_le_liesOver_of_le Q
    (show (⊥ : Ideal R) ≤ Q.under R from bot_le)
  have hn : algebraMap R B r ∉ P := by
    intro h
    change r ∈ P.under R at h
    rw [← P.over_def (⊥ : Ideal R)] at h
    exact hr (Ideal.mem_bot.mp h)
  apply hP
  exact (hp.mem_or_mem (show algebraMap R B r * b ∈ P by
    rw [← Algebra.smul_def, he]; exact P.zero_mem)).resolve_left hn

theorem reduced_free [ValuationRing R] [Module.Finite R B] : Free R B := by
  let _ : Module.IsTorsionFree R B := reduced_torsion_free
  exact IntegralCover.finite_free_of_torsion_free R B

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
