module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Wirtinger derivatives with the factor two absorbed into each derivative. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Complex Set

namespace WP.Analysis.PlanarRegularity

def dbar (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ u z 1 + I * fderiv ℝ u z I

def dz (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ u z 1 - I * fderiv ℝ u z I

theorem contDiffOn_dbar {u : ℂ → ℂ} {U : Set ℂ} {k : ℕ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) u U) : ContDiffOn ℝ k (dbar u) U := by
  have hdf : ContDiffOn ℝ k (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by simp)
  exact (hdf.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (hdf.clm_apply contDiffOn_const))

theorem contDiffOn_dz {u : ℂ → ℂ} {U : Set ℂ} {k : ℕ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) u U) : ContDiffOn ℝ k (dz u) U := by
  have hdf : ContDiffOn ℝ k (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by simp)
  exact (hdf.clm_apply contDiffOn_const).sub
    (contDiffOn_const.mul (hdf.clm_apply contDiffOn_const))

theorem differentiableAt_of_dbar_eq_zero {u : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (h : dbar u z = 0) : DifferentiableAt ℂ u z := by
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hu, ?_⟩
  simp only [dbar] at h
  have e := congrArg (fun w : ℂ => I * w) h
  rw [mul_add, ← mul_assoc I I, ← pow_two I, I_sq, neg_one_mul, mul_zero] at e
  change fderiv ℝ u z I = I * fderiv ℝ u z 1
  linear_combination -e

theorem contDiffOn_succ_of_dbar_dz {u : ℂ → ℂ} {U : Set ℂ} {k : ℕ} (hU : IsOpen U)
    (hu : DifferentiableOn ℝ u U)
    (hb : ContDiffOn ℝ k (dbar u) U) (hz : ContDiffOn ℝ k (dz u) U) :
    ContDiffOn ℝ (k + 1 : ℕ) u U := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_apply hU.uniqueDiffOn]
  refine ⟨hu, by simp, fun v => ?_⟩
  have h₁ : ContDiffOn ℝ k (fun z => (dbar u z + dz u z) / 2) U :=
    (hb.add hz).div_const 2
  have hI : ContDiffOn ℝ k (fun z => (dbar u z - dz u z) / (2 * I)) U :=
    (hb.sub hz).div_const (2 * I)
  apply ((h₁.const_smul v.re).add (hI.const_smul v.im)).congr
  intro z hzU
  rw [fderivWithin_of_isOpen hU hzU]
  symm
  change v.re • ((dbar u z + dz u z) / 2) +
    v.im • ((dbar u z - dz u z) / (2 * I)) = fderiv ℝ u z v
  have h_v : v = v.re • (1 : ℂ) + v.im • I := by simp
  have h := congrArg (fderiv ℝ u z) h_v
  simp only [map_add, map_smul] at h
  rw [h]
  congr 1
  · congr 1
    unfold dbar dz
    ring
  · congr 1
    unfold dbar dz
    field_simp [I_ne_zero]
    <;> ring

private theorem deriv_eval (u : ℂ → ℂ) (z v : ℂ)
    (h : DifferentiableAt ℝ (fderiv ℝ u) z) :
    fderiv ℝ (fun w => fderiv ℝ u w v) z =
      (ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ u) z) := by
  rw [show (fun w => fderiv ℝ u w v) = (ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ u by rfl]
  rw [fderiv_comp _ (ContinuousLinearMap.differentiableAt _) h,
    ContinuousLinearMap.fderiv]

/-- The two orders give the same real Laplacian on (C^2) functions. -/
theorem dbar_dz_eq_laplacian {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    dbar (dz u) z = Laplacian.laplacian u z ∧
      dz (dbar u) z = Laplacian.laplacian u z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₁ : DifferentiableAt ℝ (fun w => fderiv ℝ u w 1) z :=
    hd.clm_apply (differentiableAt_const 1)
  have hI : DifferentiableAt ℝ (fun w => fderiv ℝ u w I) z :=
    hd.clm_apply (differentiableAt_const I)
  have hIM : DifferentiableAt ℝ (fun w => I * fderiv ℝ u w I) z :=
    (differentiableAt_const I).mul hI
  have hSymm := hu.isSymmSndFDerivAt (by simp)
  have hMixed : fderiv ℝ (fderiv ℝ u) z 1 I = fderiv ℝ (fderiv ℝ u) z I 1 :=
    hSymm 1 I
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  unfold dbar dz
  simp only [fderiv_fun_add h₁ hIM, fderiv_fun_sub h₁ hIM,
    fderiv_const_mul hI, deriv_eval u z 1 hd, deriv_eval u z I hd,
    add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  rw [hMixed]
  constructor <;> linear_combination
    -(fderiv ℝ (fderiv ℝ u) z I I) * I_sq

end WP.Analysis.PlanarRegularity
