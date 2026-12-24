import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualInfinityBranchGauge

/-! Genuine finite Laurent cancellation for the SAME actual infinity branch gauge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveInfinityActual
open Complex Set Filter Metric Matrix
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open scoped Topology Matrix.Norms.Elementwise

lemma branchRoot_inv_pow_eq (lam : ℂ) (m : ℕ) :
    (branchRoot lam ^ m)⁻¹ = lam ^ (-(m : ℂ) / 2) := by
  rw [branchRoot, ← Complex.cpow_mul_nat, ← Complex.cpow_neg]
  congr 1
  ring

lemma branchRoot_inv_pow_hasDerivAt {lam : ℂ} (hlam : lam ∈ slitPlane) (m : ℕ) :
    HasDerivAt (fun z => (branchRoot z ^ m)⁻¹)
      (-(m : ℂ) / 2 * (branchRoot lam ^ (m + 2))⁻¹) lam := by
  have he : (fun z => (branchRoot z ^ m)⁻¹) = fun z => z ^ (-(m : ℂ) / 2) :=
    funext (fun z => branchRoot_inv_pow_eq z m)
  rw [he, branchRoot_inv_pow_eq]
  convert (Complex.hasStrictDerivAt_cpow_const (c := -(m : ℂ) / 2) hlam).hasDerivAt using 1
  congr 2
  push_cast
  ring

/-- The five actual coefficient matrices, including the PRINTED first two terms. -/
def infinityFCoefficient (k : ℤ) (x : ℂ) : Fin 5 → Mat2 :=
  let y := actualKapaevY k x
  let z := deriv (actualKapaevY k) x
  let H := actualKapaevH k x
  ![-H • sigma3, !![H ^ 2 / 2, y / 2; y / 2, H ^ 2 / 2],
    ((2 * H * y + z) / 4) • sigmaJ,
    ((2 * H ^ 2 * y + 2 * H * z + x + 2 * y ^ 2) / 8) • sigma1,
    ((1 + 2 * H ^ 2 * z + 2 * H * x + 4 * H * y ^ 2) / 16) • sigmaJ]

lemma infinityFCoefficient_printed_second (k : ℤ) (x : ℂ) :
    infinityFCoefficient k x 1 = ((actualKapaevH k x) ^ 2 / 2) • (1 : Mat2) +
      (actualKapaevY k x / 2) • sigma1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [infinityFCoefficient, sigma1]

def infinityF5 (k : ℤ) (x lam : ℂ) : Mat2 :=
  1 + ∑ i : Fin 5, (branchRoot lam ^ (i.val + 1))⁻¹ • infinityFCoefficient k x i

def infinityF5Derivative (k : ℤ) (x lam : ℂ) : Mat2 :=
  ∑ i : Fin 5, (-(i.val + 1 : ℂ) / 2 * (branchRoot lam ^ (i.val + 3))⁻¹) •
    infinityFCoefficient k x i

lemma infinityF5_hasDerivAt (k : ℤ) (x : ℂ) {lam : ℂ} (hlam : lam ∈ slitPlane) :
    HasDerivAt (infinityF5 k x) (infinityF5Derivative k x lam) lam := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (branchRoot_inv_pow_hasDerivAt hlam (i.val + 1)).smul_const (infinityFCoefficient k x i))
  convert! hd.const_add (1 : Mat2) using 1
  simp only [infinityF5Derivative, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Actual transformed defect; its derivative term is PROVED to be the derivative of F5. -/
def infinityE5 (k : ℤ) (x lam : ℂ) : Mat2 :=
  branchCoefficient k x lam * infinityF5 k x lam -
    infinityF5 k x lam * ((2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3) -
      infinityF5Derivative k x lam

/-- Five explicit finite convolution coefficients; no asymptotic or vanishing fields occur. -/
def infinityECoefficient (k : ℤ) (x : ℂ) : Fin 5 → Mat2 :=
  let y := actualKapaevY k x
  let z := deriv (actualKapaevY k) x
  let f := infinityFCoefficient k x
  let a1 : Mat2 := (-2 * y) • sigmaJ
  let a0 : Mat2 := -z • sigma1
  let am1 : Mat2 := (x / 2 + y ^ 2) • (sigma3 - sigmaJ)
  let am2 : Mat2 := (-1 / 4 : ℂ) • sigma1
  ![a1 * f 3 + a0 * f 2 + am1 * f 1 - (x / 2) • (f 1 * sigma3) +
      am2 * f 0 + (1 / 2 : ℂ) • f 0,
    a1 * f 4 + a0 * f 3 + am1 * f 2 - (x / 2) • (f 2 * sigma3) + am2 * f 1 + f 1,
    a0 * f 4 + am1 * f 3 - (x / 2) • (f 3 * sigma3) + am2 * f 2 + (3 / 2 : ℂ) • f 2,
    am1 * f 4 - (x / 2) • (f 4 * sigma3) + am2 * f 3 + (2 : ℂ) • f 3,
    am2 * f 4 + (5 / 2 : ℂ) • f 4]

/-- All non-decaying and t^-1,t^-2 terms are actually cancelled in Lean. -/
theorem infinityE5_exact_laurent (k : ℤ) (x : ℂ) {lam : ℂ} (hlam : lam ≠ 0) :
    infinityE5 k x lam = ∑ i : Fin 5,
      (branchRoot lam ^ (i.val + 3))⁻¹ • infinityECoefficient k x i := by
  have ht := branchRoot_ne_zero hlam
  dsimp only [infinityE5, infinityF5, infinityF5Derivative, branchCoefficient,
    infinityFCoefficient, infinityECoefficient, sigma1, sigma3, sigmaJ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.one_apply,
      Fin.sum_univ_succ] <;> field_simp <;> ring

end WP.Analysis.PainleveInfinityActual
