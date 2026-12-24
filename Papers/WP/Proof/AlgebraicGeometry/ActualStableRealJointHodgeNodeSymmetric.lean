import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicGRR

/-! Symmetric expression for the actual two cotangent classes in the loop correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open ComplexEtale ComplexEtale.Pieces Clutch

private theorem stable : 2 < 2 * 3 + (0 + 2) := by decide
local instance : CommRing (Carrier stable) := ring stable
local instance : Algebra ℝ (Carrier stable) := algebra stable
local notation "P" => marked stable 0
local notation "Q" => marked stable 1

def symmetricEight {A : Type} [CommRing A] (s p : A) : A :=
  s ^ 8 - 9 * p * s ^ 6 + 27 * p ^ 2 * s ^ 4 - 30 * p ^ 3 * s ^ 2 + 9 * p ^ 4

theorem symmetric_eight {A : Type} [CommRing A] (x y : A) :
    (∑ i ∈ Finset.range 9, (-1 : A) ^ i * (x ^ i * y ^ (8 - i))) =
      symmetricEight (x + y) (x * y) := by
  norm_num [Finset.sum_range_succ,symmetricEight]
  ring

private theorem pair {A : Type} [CommRing A] [Algebra ℝ A] (p : Fin 2 → A) :
    (∑ i ∈ Finset.range 9, ((-1 : ℝ) ^ i) •
      markedProduct p (fun j => ([(i : ℤ),((8-i : ℕ) : ℤ)].get j).toNat)) =
      symmetricEight (p 0 + p 1) (p 0 * p 1) := by
  rw [← symmetric_eight]
  apply Finset.sum_congr rfl
  intro i _
  rw [markedProduct,Fin.prod_univ_two,Algebra.smul_def,map_pow,map_neg,map_one]
  change (-1 : A) ^ i * (p 0 ^ (i : ℤ).toNat * p 1 ^ ((8-i : ℕ) : ℤ).toNat) = _
  simp

theorem loop_symmetric :
    loopClass = symmetricEight (P + Q) (P * Q) :=
  @pair (Carrier stable) (ring stable) (algebra stable) (marked stable)

theorem loop_pair_symmetric {N : ℕ} (U : (domains stable).FiniteCover N) :
    Loop.pairing stable U (symmetricEight (P + Q) (P * Q)) =
      95800320 * toddDegree := by
  rw [← loop_symmetric,Loop.pairing_eq]
  have h : actualIntegral stable loopClass = altEight := by
    rw [altEight,← loop_sum_eq,loopSum,Loop.pairing_eq]
  rw [h,todd_degree_eq,nonLoop_zero]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
