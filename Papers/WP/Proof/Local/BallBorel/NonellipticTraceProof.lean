import Papers.WP.Proof.Local.T0.PSLFreeActionOrdinaryTorsion
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

/-! Minimal actual PSL nonelliptic-trace leaf. The SL fixed-point proof below
is copied unchanged from HyperbolicAxisClassification to avoid importing its
unrelated source-surface data. No cut/tree/quotient-source module is imported. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.NonellipticTraceProof

theorem exists_fixedPoint_of_abs_trace_lt_two (A : SL(2, ℝ))
    (hA : |Matrix.trace A.val| < 2) : ∃ z : ℍ, A • z = z := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hgval : g.val = A.val := by simp [g]
  have hdet : g.val.det = 1 := hgval ▸ A.property
  have hell : g.IsElliptic := by
    change g.val.discr < 0
    rw [Matrix.discr_fin_two, hgval, A.property]
    have hh := abs_lt.mp hA
    nlinarith [sq_nonneg (Matrix.trace A.val)]
  refine ⟨UpperHalfPlane.fixedPt g hell, ?_⟩
  exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by rw [hdet]; norm_num) hell).mpr rfl

theorem abs_trace_ge_two (Gamma : Subgroup PSL(2, ℝ)) [DiscreteTopology Gamma]
    (hTF : ∀ (a : Gamma) (m : ℕ), 0 < m → a ^ m = 1 → a = 1) (A : SL(2, ℝ))
    (hA : (QuotientGroup.mk A : PSL(2, ℝ)) ∈ Gamma) : 2 ≤ |Matrix.trace A.val| := by
  let : IsCancelSMul Gamma ℍ := by
    apply WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order Gamma
    intro a ha
    obtain ⟨m, hm, hpow⟩ := ha.exists_pow_eq_one
    exact hTF a m hm hpow
  by_contra hlt
  obtain ⟨z, hz⟩ := exists_fixedPoint_of_abs_trace_lt_two
    A (lt_of_not_ge hlt)
  let g : Gamma := ⟨QuotientGroup.mk A, hA⟩
  have hg : g = 1 := IsCancelSMul.eq_one_of_smul (show g • z = z from hz)
  have hmk : (QuotientGroup.mk A : PSL(2, ℝ)) = 1 := congrArg (fun b : Gamma => (b : PSL(2, ℝ))) hg
  have hcent : A ∈ Subgroup.center SL(2, ℝ) := (QuotientGroup.eq_one_iff A).1 hmk
  obtain ⟨r, hr, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hcent
  have hr' : r ^ 2 = 1 := by simpa using hr
  have hrs : r = 1 ∨ r = -1 := sq_eq_one_iff.mp hr'
  have ht : |Matrix.trace A.val| = 2 := by
    rw [← hscalar]
    rcases hrs with rfl | rfl <;> norm_num [Matrix.trace_fin_two, Matrix.scalar]
  exact (not_lt_of_ge ht.ge) (lt_of_not_ge hlt)

end WP.V5.Local.NonellipticTraceProof
