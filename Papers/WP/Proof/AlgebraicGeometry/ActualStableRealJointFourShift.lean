import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourLogDegree

/-! Evaluate the shifted Chern integral for every four-point boundary length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

local notation "r₃" => (show 2 < 2 * 0 + 3 from by decide)
local notation "r₄" => (show 2 < 2 * 0 + 4 from by decide)
local notation "d₄" => (![1,0,0,0] : Fin 4 → ℕ)


theorem marked_single_value (D : DMClasses.{0} 0 4) (i : Fin 4) :
    mixedIntegral D 0 (Pi.single i 1) = D.integral (D.psi i) := by
  rw [mixedIntegral,pow_zero,one_mul]
  apply congrArg D.integral
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same,pow_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,pow_zero]
  simp

theorem four_mark_value (D : ∀ g n, DMClasses.{0} g n) (H : OnJointAtlas D) (i : Fin 4) :
    (D 0 4).integral ((D 0 4).psi i) = 1 := by
  rw [← marked_single_value,mixed_identity r₄ D H,← geometricPsi_ofFn r₄,
      geometricPsi_four_all _ (by simp)]
  apply ite_eq_left
  constructor
  · intro a ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    exact Int.natCast_nonneg _
  rw [List.map_ofFn,List.sum_ofFn]
  simp [Pi.single_apply]

theorem four_kappa_value (D : ∀ g n, DMClasses.{0} g n) (H : OnJointAtlas D) :
    (D 0 4).integral (D 0 4).kappa₁ = 1 := by
  have h := (mixed_identity r₄ D H 1 0).trans four_log_degree
  simpa only [mixedIntegral,pow_one,Pi.zero_apply,pow_zero,Finset.prod_const_one,
    mul_one] using h

theorem four_shift_value (D : ∀ g n, DMClasses.{0} g n) (H : OnJointAtlas D)
    (L : Fin 4 → ℝ) :
    let C := D 0 4
    C.integral ((C.wpClass + ∑ i, (L i ^ 2 / 2) • C.psi i) ^ WP.dimension 0 4) /
      (WP.dimension 0 4).factorial = 2 * Real.pi ^ 2 + ∑ j, L j ^ 2 / 2 := by
  dsimp only
  simp only [show WP.dimension 0 4 = 1 from rfl,pow_one,Nat.factorial_one,Nat.cast_one,
    div_one,(D 0 4).wolpert,map_add,map_smul,map_sum,smul_eq_mul,four_kappa_value D H,
    four_mark_value D H,mul_one]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
