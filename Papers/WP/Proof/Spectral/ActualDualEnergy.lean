import Papers.WP.Proof.Spectral.V5ActualLaplacian

/-! Minimal investigation of the closed form fixed by the actual Laplacian.
The extended energy below is a literal dual supremum on the SAME actual H and
closed operator. It is not an arbitrary energy field. Identification with the
physical Sobolev energy and closed-form properties require independent classical
proofs; no such identification, cap estimate, or min--max conclusion is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.DenseSpectral.ActualDualEnergy
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The canonical nonnegative extended quadratic-form candidate, fixed by A:
sup_{v in D(A)} (2 Re<u,Av> - Re<v,Av>). There is no factor 1/2.
Its status as the closed form of A uses A's independent nonnegative
self-adjointness theorem, not a result field in this definition. -/
def energy (hG : GraphSingleValued (closedDifferentialGraph Γ)) (u : H Γ) : ℝ≥0∞ :=
  ⨆ v : (laplacian Γ hG).domain,
    ENNReal.ofReal (2 * (inner ℂ u (laplacian Γ hG v)).re -
      (inner ℂ (v : H Γ) (laplacian Γ hG v)).re)

/-- Literal finite-energy set. No unproved linear, H1, trace, or gluing
property is built into its carrier. -/
def finiteEnergySet (hG : GraphSingleValued (closedDifferentialGraph Γ)) : Set (H Γ) :=
  {u | energy Γ hG u < ⊤}

/-- A basic normalization check with an explicit ordinary fixed-operator
nonnegativity premise. It does not consume a temporary classical admission. -/
theorem energy_zero_of_nonnegative
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hnonnegative : ∀ v : (laplacian Γ hG).domain,
      0 ≤ (inner ℂ (v : H Γ) (laplacian Γ hG v)).re) :
    energy Γ hG 0 = 0 := by
  apply le_antisymm _ bot_le
  unfold energy
  refine iSup_le fun v => ?_
  apply le_of_eq
  apply ENNReal.ofReal_eq_zero.mpr
  simpa only [inner_zero_left, Complex.zero_re, mul_zero, zero_sub] using
    neg_nonpos.mpr (hnonnegative v)

theorem zero_mem_finiteEnergySet_of_nonnegative
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hnonnegative : ∀ v : (laplacian Γ hG).domain,
      0 ≤ (inner ℂ (v : H Γ) (laplacian Γ hG v)).re) :
    0 ∈ finiteEnergySet Γ hG := by
  change energy Γ hG 0 < ⊤
  rw [energy_zero_of_nonnegative Γ hG hnonnegative]
  exact ENNReal.zero_lt_top

#print energy
#print finiteEnergySet
#print axioms energy
#print axioms finiteEnergySet
#print axioms energy_zero_of_nonnegative
#print axioms zero_mem_finiteEnergySet_of_nonnegative
end WP.V5.DenseSpectral.ActualDualEnergy
