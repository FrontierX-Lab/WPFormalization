import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualGaussValuationChartCore

/-! Primitive representatives in a localization at a point of the affine line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function TensorProduct Polynomial IsLocalRing
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]

theorem polynomial_content (p : V[X]) (hp : p ≠ 0) :
    ∃ (d : V) (q : V[X]), (∃ i, q.coeff i = 1) ∧ C d * q = p := by
  classical
  let n := p.natDegree + 1
  let i : Fin n := ⟨p.natDegree, Nat.lt_succ_self _⟩
  let a := algebraMap V (FractionRing V)
  have hinj := IsFractionRing.injective V (FractionRing V)
  have hi : p.coeff i ≠ 0 := leadingCoeff_ne_zero.mpr hp
  obtain ⟨j,u,_,hu,h⟩ := actualValuationColumn_normalize V
    (fun k : Fin n => a (p.coeff k)) i (by simpa [a] using hinj.ne hi)
  refine ⟨p.coeff j, ofFn n u, ⟨j, ?_⟩, ?_⟩
  · rw [ofFn_coeff_eq_val_of_lt u j.isLt, hu]
  ext m
  rw [coeff_C_mul]
  by_cases hm : m < n
  · rw [ofFn_coeff_eq_val_of_lt u hm]
    apply hinj
    rw [map_mul,mul_comm]
    exact h ⟨m,hm⟩
  · rw [ofFn_coeff_eq_zero_of_ge u (le_of_not_gt hm), mul_zero,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (le_of_not_gt hm))]

variable {R S : Type} [CommRing R] [CommRing S] [Algebra V R] [Algebra R S]
    [Algebra V[X] R] [IsScalarTower V V[X] R] (M : Submonoid V[X]) [IsLocalization M R]
    (hz : ∀ p : V[X], algebraMap R S (algebraMap V[X] R p) = 0 ↔
      p ∈ Ideal.map C (maximalIdeal V))

include hz M in
theorem chart_factor (r : R) :
    ∃ (d : V) (u : R), algebraMap R S u ≠ 0 ∧ algebraMap V R d * u = r := by
  obtain ⟨⟨p,s⟩,hp⟩ := IsLocalization.surj M r
  change r * algebraMap V[X] R s.val = algebraMap V[X] R p at hp
  obtain ⟨a,ha⟩ := IsLocalization.map_units R s
  have hq : ∃ (d : V) (q : V[X]), (∃ i, q.coeff i = 1) ∧ C d * q = p := by
    by_cases h : p = 0
    · exact ⟨0,1,⟨0,by simp⟩,by simp [h]⟩
    exact polynomial_content p h
  obtain ⟨d,q,⟨j,hj⟩,hq⟩ := hq
  refine ⟨d,algebraMap V[X] R q * ↑a⁻¹,?_,?_⟩
  · intro h
    have hn : algebraMap R S (algebraMap V[X] R q) = 0 := by
      rw [map_mul] at h
      exact ((a⁻¹).isUnit.map (algebraMap R S)).mul_left_eq_zero.mp h
    have hm := Ideal.mem_map_C_iff.mp ((hz _).mp hn) j
    rw [hj] at hm
    exact notMem_maximalIdeal.mpr isUnit_one hm
  · rw [← mul_assoc, IsScalarTower.algebraMap_apply V V[X] R, ← map_mul]
    change algebraMap V[X] R (C d * q) * _ = _
    rw [hq, ← hp, ← ha, mul_assoc, Units.mul_inv, mul_one]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
