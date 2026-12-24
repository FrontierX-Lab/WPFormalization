import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopPairing

/-! Ordered normalization of the genus-four degree-nine node terms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open ComplexEtale ComplexEtale.Pieces Clutch

private theorem loop_stable : 2 < 2 * 3 + (0 + 2) := by decide

/-- The powers of the two cotangent classes at the marked preimages of the node. -/
def loopPowers (a b : ℕ) : Carrier loop_stable :=
  @markedProduct 2 (Carrier loop_stable) (ring loop_stable) (marked loop_stable)
    (fun i => ([(a : ℤ), (b : ℤ)].get i).toNat)

theorem loop_powers_eq (a b : ℕ) :
    actualIntegral loop_stable (loopPowers a b) = geometricPsi 3 [(a : ℤ), (b : ℤ)] := by
  rw [geometricPsi_eq 3 [(a : ℤ), (b : ℤ)] loop_stable (by simp),
    actual_pure]
  rfl

private def alternate {A : Type} [AddCommMonoid A] [Module ℝ A] (f : ℕ → ℕ → A) : A :=
  ∑ i ∈ Finset.range 9, ((-1 : ℝ) ^ i) • f i (8-i)

private theorem alternate_map {A : Type} [AddCommMonoid A] [Module ℝ A]
    (I : A →ₗ[ℝ] ℝ) (f : ℕ → ℕ → A) :
    I (alternate f) = ∑ i ∈ Finset.range 9, (-1 : ℝ) ^ i * I (f i (8-i)) := by
  simp only [alternate,map_sum,map_smul,smul_eq_mul]

/-- The degree-eight alternating class on the normalization of the nonseparating node. -/
def loopClass : Carrier loop_stable := alternate loopPowers

def loopSum : ℝ := by
  let _ := actual_compact loop_stable
  exact Loop.pairing loop_stable (compactCover (comparisons loop_stable)) loopClass

theorem loop_sum_eq :
    loopSum = ∑ i ∈ Finset.range 9, (-1 : ℝ) ^ i * geometricPsi 3 [(i : ℤ),8 - (i : ℤ)] := by
  rw [loopSum,Loop.pairing_eq,loopClass,alternate_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [loop_powers_eq,Nat.cast_sub h,Nat.cast_ofNat]

variable {j : ℕ}

def branchPower (r : 2 < 2 * j + (0 + 1)) (a : ℕ) : Carrier r :=
  @markedProduct 1 (Carrier r) (ring r) (marked r) (fun _ => a)

theorem branch_power_eq (r : 2 < 2 * j + (0 + 1)) (a : ℕ) :
    actualIntegral r (branchPower r a) = geometricPsi j [(a : ℤ)] := by
  rw [geometricPsi_eq j [(a : ℤ)] r (by simp),actual_pure]
  rw [branchPower]
  have h : (fun i : Fin 1 => ([(a : ℤ)].get i).toNat) = fun _ => a := by
    funext i
    rw [Subsingleton.elim i 0]
    simp
  exact congrArg (fun d : Fin 1 → ℕ =>
    actualIntegral r (@markedProduct 1 (Carrier r) (ring r) (marked r) d)) h.symm

/-- The two one-pointed components of an ordered separating node. -/
def branchPair (hj : 0 < j ∧ j < 4) (a b : ℕ) : ℝ := by
  have r : 2 < 2 * j + (0 + 1) := by omega
  have s : 2 < 2 * (4-j) + (0 + 1) := by omega
  let _ := actual_compact r
  let _ := actual_compact s
  exact Separating.pairing r s (compactCover (comparisons r)) (compactCover (comparisons s))
    (branchPower r a) (branchPower s b)

theorem branch_pair_eq (hj : 0 < j ∧ j < 4) (a b : ℕ) :
    branchPair hj a b = geometricPsi j [(a : ℤ)] * geometricPsi (4-j) [(b : ℤ)] := by
  rw [branchPair,Separating.pairing_eq,branch_power_eq,branch_power_eq]

def separatingTerms (hj : 0 < j ∧ j < 4) : ℝ :=
  ∑ i ∈ Finset.range 9, (-1 : ℝ) ^ i * branchPair hj i (8-i)

/-- In each ordered separating stratum only the top degree on both factors survives. -/
theorem separating_terms_eq (hj : 0 < j ∧ j < 4) :
    separatingTerms hj = (-1 : ℝ) ^ (3*j-2) *
      (geometricPsi j [3*(j : ℤ)-2] * geometricPsi (4-j) [3*((4-j : ℕ) : ℤ)-2]) := by
  rw [separatingTerms,Finset.sum_eq_single_of_mem (3*j-2) (Finset.mem_range.mpr (by omega))]
  · rw [branch_pair_eq,show ((3*j-2 : ℕ) : ℤ) = 3*(j : ℤ)-2 by omega,
      show ((8-(3*j-2) : ℕ) : ℤ) = 3*((4-j : ℕ) : ℤ)-2 by omega]
  intro i _ hi
  have hz : geometricPsi j [(i : ℤ)] = 0 := by
    apply geometricPsi_vanish _ _ (.inr (.inr ?_))
    simp only [List.sum_singleton,List.length_singleton]
    omega
  rw [branch_pair_eq,hz,zero_mul,mul_zero]

/-- Both orders of the two positive genera are included. -/
def sepSum : ℝ :=
  separatingTerms (j := 1) (by decide) + separatingTerms (j := 2) (by decide) +
    separatingTerms (j := 3) (by decide)

theorem sep_sum_eq :
    sepSum = -2 * geometricPsi 1 [1] * geometricPsi 3 [7] + geometricPsi 2 [4] ^ 2 := by
  norm_num [sepSum,separating_terms_eq]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
