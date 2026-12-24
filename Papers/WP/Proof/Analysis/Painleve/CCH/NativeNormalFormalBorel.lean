import Papers.WP.Proof.Analysis.Painleve.IntegratedBorelCoefficients
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeParameterLift
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeSmallFullAsymptotic

/-! The fixed actual Borel series, transformed by the original normal matrix.
Formal equations are freshly proved here; no unreviewed archive is imported. -/
noncomputable section
namespace WP.Analysis.PainleveNativeNormalAsymptotic
open PowerSeries PainleveBorel

def scalarFormalCoeff (n : ℕ) : ℂ := (integratedCoefficient (n - 1) : ℂ)
def scalarFormalSeries : PowerSeries ℂ := PowerSeries.mk scalarFormalCoeff
def formalD (F : PowerSeries ℂ) : PowerSeries ℂ := -(PowerSeries.X ^ 2 * derivative F)
def formalDen : PowerSeries ℂ := 16 + PowerSeries.X ^ 2

def formalMatrix : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ) :=
  !![C (1 / 8 : ℂ) * (4 - PowerSeries.X), C (1 / 8 : ℂ) * (4 + PowerSeries.X);
    C (1 / 8 : ℂ) * (-4 - PowerSeries.X), C (1 / 8 : ℂ) * (4 - PowerSeries.X)]

def formalInverse : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ) :=
  !![4 * (4 - PowerSeries.X) * formalDen⁻¹, -4 * (4 + PowerSeries.X) * formalDen⁻¹;
    4 * (4 + PowerSeries.X) * formalDen⁻¹, 4 * (4 - PowerSeries.X) * formalDen⁻¹]

def formalSlope : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ) :=
  !![C (-1 / 8 : ℂ), C (1 / 8 : ℂ); C (-1 / 8 : ℂ), C (-1 / 8 : ℂ)]

def formalNativeRHS (U : Fin 2 → PowerSeries ℂ) : Fin 2 → PowerSeries ℂ :=
  ![U 1, U 0 - PowerSeries.X * U 1 + C (392 / 625 : ℂ) * PowerSeries.X ^ 4 +
    C (1 / 2 : ℂ) * (U 0) ^ 2]

def formalF0 : Fin 2 → PowerSeries ℂ :=
  (4 * C (392 / 625 : ℂ) * PowerSeries.X ^ 4 * formalDen⁻¹) •
    ![-(4 + PowerSeries.X), 4 - PowerSeries.X]

def formalG (Y : Fin 2 → PowerSeries ℂ) : Fin 2 → PowerSeries ℂ :=
  (PowerSeries.X ^ 2 * formalDen⁻¹) •
      (!![PowerSeries.X - 2, 4 - C (1 / 2 : ℂ) * PowerSeries.X;
        -4 - C (1 / 2 : ℂ) * PowerSeries.X, PowerSeries.X + 2]).mulVec Y +
    (C (1 / 32 : ℂ) * ((4 - PowerSeries.X) * Y 0 + (4 + PowerSeries.X) * Y 1) ^ 2 * formalDen⁻¹) •
      ![-(4 + PowerSeries.X), 4 - PowerSeries.X]

def formalRHS (Y : Fin 2 → PowerSeries ℂ) : Fin 2 → PowerSeries ℂ :=
  ![-Y 0, Y 1] - (C (1 / 2 : ℂ) * PowerSeries.X) • Y + formalF0 + formalG Y

def NormalFormalSolution (Y : Fin 2 → PowerSeries ℂ) : Prop :=
  (∀ i : Fin 2, PowerSeries.coeff 0 (Y i) = 0 ∧ PowerSeries.coeff 1 (Y i) = 0) ∧
    (fun i => formalD (Y i)) = formalRHS Y

def borelNormalFormal : Fin 2 → PowerSeries ℂ :=
  formalInverse.mulVec ![scalarFormalSeries, formalD scalarFormalSeries]

def ScalarFormalCoefficients (a : ℕ → ℂ) : Prop :=
  a 0 = 0 ∧ a 1 = 0 ∧ ∀ n, a (n + 2) = (n : ℂ) ^ 2 * a n -
    (1 / 2 : ℂ) * ∑ j ∈ Finset.range (n + 1), a (j + 1) * a (n + 1 - j) -
    if n = 2 then (392 / 625 : ℂ) else 0

lemma scalarFormalCoeff_spec : ScalarFormalCoefficients scalarFormalCoeff := by
  refine ⟨by simp [scalarFormalCoeff, integratedCoefficient_zero],
    by simp [scalarFormalCoeff, integratedCoefficient_zero], ?_⟩
  intro n
  have h := congrArg (fun q : ℚ => (q : ℂ)) (integratedCoefficient_recursion n)
  push_cast at h
  have hcast : ((if n = 2 then 392 / 625 else 0 : ℚ) : ℂ) =
      if n = 2 then (392 / 625 : ℂ) else 0 := by
    split_ifs <;> norm_num
  rw [hcast] at h
  unfold scalarFormalCoeff
  rw [show n + 2 - 1 = n + 1 by omega, h]
  congr 2
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_sub_cancel, show n + 1 - j - 1 = n - j by omega]

lemma scalarFormalCoeff_unique (a : ℕ → ℂ) (ha : ScalarFormalCoefficients a) :
    a = scalarFormalCoeff := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact ha.1.trans scalarFormalCoeff_spec.1.symm
    rcases n with _ | n
    · exact ha.2.1.trans scalarFormalCoeff_spec.2.1.symm
    rw [ha.2.2 n, scalarFormalCoeff_spec.2.2 n, ih n (by omega)]
    congr 2
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjn := Finset.mem_range.mp hj
    rw [ih (j + 1) (by omega), ih (n + 1 - j) (by omega)]

lemma coeff_formalD_zero (F : PowerSeries ℂ) : PowerSeries.coeff 0 (formalD F) = 0 := by
  simp [formalD]

lemma coeff_formalD_succ (F : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (formalD F) = -(n : ℂ) * PowerSeries.coeff n F := by
  cases n with
  | zero => simp [formalD, coeff_X_pow_mul']
  | succ n =>
    simp only [formalD, map_neg]
    rw [show n + 1 + 1 = n + 2 by omega, coeff_X_pow_mul, coeff_derivative]
    push_cast
    ring

lemma coeff_X_mul_succ (F : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * F) = PowerSeries.coeff n F := by
  simpa only [pow_one] using coeff_X_pow_mul F 1 n

lemma coeff_scalar_square (a : ℕ → ℂ) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.mk a) ^ 2) =
      ∑ i ∈ Finset.range (n + 1), a i * a (n - i) := by
  rw [pow_two, coeff_mul]
  simp only [coeff_mk]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j) n

lemma coeff_scalar_square_inner (a : ℕ → ℂ) (h0 : a 0 = 0) (n : ℕ) :
    PowerSeries.coeff (n + 2) ((PowerSeries.mk a) ^ 2) =
      ∑ j ∈ Finset.range (n + 1), a (j + 1) * a (n + 1 - j) := by
  rw [coeff_scalar_square, Finset.sum_range_succ]
  simp only [Nat.sub_self, h0, mul_zero, add_zero]
  rw [Finset.sum_range_succ']
  simp only [h0, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  omega

lemma native_equation_coeff (a : ℕ → ℂ) (h0 : a 0 = 0) (n : ℕ) :
    (PowerSeries.coeff (n + 2) (formalD (formalD (PowerSeries.mk a))) =
      PowerSeries.coeff (n + 2) (PowerSeries.mk a - PowerSeries.X * formalD (PowerSeries.mk a) +
        C (1 / 2 : ℂ) * (PowerSeries.mk a) ^ 2 + C (392 / 625 : ℂ) * PowerSeries.X ^ 4)) ↔
    a (n + 2) = (n : ℂ) ^ 2 * a n -
      (1 / 2 : ℂ) * (∑ j ∈ Finset.range (n + 1), a (j + 1) * a (n + 1 - j)) -
      (if n = 2 then (392 / 625 : ℂ) else 0) := by
  rw [show n + 2 = (n + 1) + 1 by omega, coeff_formalD_succ, coeff_formalD_succ]
  simp only [map_add, map_sub, coeff_mk, coeff_C_mul]
  rw [coeff_X_mul_succ, coeff_formalD_succ]
  rw [show n + 1 + 1 = n + 2 by omega, coeff_scalar_square_inner a h0, coeff_X_pow]
  have hi : n + 2 = 4 ↔ n = 2 := by omega
  simp only [hi, Nat.cast_add, Nat.cast_one, coeff_mk]
  split_ifs <;> simp only [mul_one, mul_zero] <;>
    constructor <;> intro h <;> linear_combination -h

lemma scalar_coefficients_iff_equation (a : ℕ → ℂ) :
    ScalarFormalCoefficients a ↔ a 0 = 0 ∧ a 1 = 0 ∧
      formalD (formalD (PowerSeries.mk a)) =
        PowerSeries.mk a - PowerSeries.X * formalD (PowerSeries.mk a) +
        C (1 / 2 : ℂ) * (PowerSeries.mk a) ^ 2 + C (392 / 625 : ℂ) * PowerSeries.X ^ 4 := by
  constructor
  · intro ha
    refine ⟨ha.1, ha.2.1, ?_⟩
    ext m
    rcases m with _ | m
    · simp [formalD, ha.1]
    rcases m with _ | n
    · simp [coeff_formalD_succ, coeff_formalD_zero, coeff_scalar_square,
        coeff_X_pow, ha.1, ha.2.1, Finset.sum_range_succ]
    · exact (native_equation_coeff a ha.1 n).2 (ha.2.2 n)
  · rintro ⟨h0,h1,he⟩
    exact ⟨h0,h1,fun n =>
      (native_equation_coeff a h0 n).1 (congrArg (PowerSeries.coeff (n + 2)) he)⟩


lemma formal_den_unit : formalDen * formalDen⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  change constantCoeff (C (16 : ℂ) + PowerSeries.X ^ 2) ≠ 0
  norm_num

lemma formal_eighth : (8 : PowerSeries ℂ) * C (1 / 8 : ℂ) = 1 := by
  change C (8 : ℂ) * C (1 / 8 : ℂ) = 1
  rw [← map_mul]
  norm_num

lemma formal_half : (2 : PowerSeries ℂ) * C (1 / 2 : ℂ) = 1 := by
  change C (2 : ℂ) * C (1 / 2 : ℂ) = 1
  rw [← map_mul]
  norm_num

lemma formal_thirtysecond : (32 : PowerSeries ℂ) * C (1 / 32 : ℂ) = 1 := by
  change C (32 : ℂ) * C (1 / 32 : ℂ) = 1
  rw [← map_mul]
  norm_num

lemma formal_inverse_mul : formalInverse * formalMatrix = 1 := by
  have hd := formal_den_unit
  have he := formal_eighth
  unfold formalDen at hd
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [formalInverse, formalMatrix, formalDen, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals grind

lemma formal_mul_inverse : formalMatrix * formalInverse = 1 := by
  have hd := formal_den_unit
  have he := formal_eighth
  unfold formalDen at hd
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [formalInverse, formalMatrix, formalDen, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals grind

lemma formal_jet (Y : Fin 2 → PowerSeries ℂ) :
    formalMatrix.mulVec (formalRHS Y) - (PowerSeries.X : PowerSeries ℂ) ^ 2 • formalSlope.mulVec Y =
      formalNativeRHS (formalMatrix.mulVec Y) := by
  have hd := formal_den_unit
  have he := formal_eighth
  have hh := formal_half
  have ht := formal_thirtysecond
  have hn : C (-1 / 8 : ℂ) = -C (1 / 8 : ℂ) := by rw [← map_neg]; congr 1; ring
  have ha : C (1 / 8 : ℂ) = 4 * C (1 / 32 : ℂ) := by
    change C (1 / 8 : ℂ) = C (4 : ℂ) * C (1 / 32 : ℂ)
    rw [← map_mul]
    norm_num
  have hab : C (1 / 8 : ℂ) * C (1 / 2 : ℂ) = 2 * C (1 / 32 : ℂ) := by
    change C (1 / 8 : ℂ) * C (1 / 2 : ℂ) = C (2 : ℂ) * C (1 / 32 : ℂ)
    simp only [← map_mul]
    norm_num
  unfold formalDen at hd
  funext i
  fin_cases i <;>
    simp [formalMatrix, formalRHS, formalF0, formalG, formalSlope,
      formalNativeRHS, formalDen, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul, hn]
  all_goals grind


lemma formal_D_forward (Y : Fin 2 → PowerSeries ℂ) :
    (fun i => formalD ((formalMatrix.mulVec Y) i)) =
      formalMatrix.mulVec (fun i => formalD (Y i)) -
        (PowerSeries.X : PowerSeries ℂ) ^ 2 • formalSlope.mulVec Y := by
  have hn : C (-1 / 8 : ℂ) = -C (1 / 8 : ℂ) := by rw [← map_neg]; congr 1; ring
  have hfour : derivative (4 : PowerSeries ℂ) = 0 := by
    change derivative (C (4 : ℂ)) = 0
    simp
  funext i
  fin_cases i <;>
    simp [formalD, formalMatrix, formalSlope, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Derivation.leibniz, hn, hfour] <;> ring

lemma formal_mulVec_initial
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)) (U : Fin 2 → PowerSeries ℂ)
    (hU : ∀ i, PowerSeries.coeff 0 (U i) = 0 ∧ PowerSeries.coeff 1 (U i) = 0) :
    ∀ i, PowerSeries.coeff 0 ((A.mulVec U) i) = 0 ∧ PowerSeries.coeff 1 ((A.mulVec U) i) = 0 := by
  obtain ⟨h00, h01⟩ := hU 0
  obtain ⟨h10, h11⟩ := hU 1
  simp only [coeff_zero_eq_constantCoeff] at h00 h10
  intro i
  constructor <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coeff_zero_eq_constantCoeff,
      coeff_one_mul, h00, h01, h10, h11]

lemma formal_equation_iff (Y : Fin 2 → PowerSeries ℂ) :
    (fun i => formalD (Y i)) = formalRHS Y ↔
      (fun i => formalD ((formalMatrix.mulVec Y) i)) =
        formalNativeRHS (formalMatrix.mulVec Y) := by
  rw [formal_D_forward, ← formal_jet]
  constructor
  · intro h
    rw [h]
  · intro h
    have hm := sub_left_inj.mp h
    have hn := congrArg (formalInverse.mulVec) hm
    simpa only [Matrix.mulVec_mulVec, formal_inverse_mul, Matrix.one_mulVec] using hn

lemma borelNormalFormal_forward :
    formalMatrix.mulVec borelNormalFormal =
      ![PowerSeries.mk scalarFormalCoeff,
        formalD (PowerSeries.mk scalarFormalCoeff)] := by
  rw [borelNormalFormal, Matrix.mulVec_mulVec, formal_mul_inverse,
    Matrix.one_mulVec]
  rfl


theorem borelNormalFormal_solution :
    NormalFormalSolution borelNormalFormal := by
  constructor
  · apply formal_mulVec_initial
    intro i
    fin_cases i
    · change PowerSeries.coeff 0 (PowerSeries.mk scalarFormalCoeff) = 0 ∧
        PowerSeries.coeff 1 (PowerSeries.mk scalarFormalCoeff) = 0
      simpa only [coeff_mk] using
        And.intro scalarFormalCoeff_spec.1 scalarFormalCoeff_spec.2.1
    · change PowerSeries.coeff 0 (formalD (PowerSeries.mk scalarFormalCoeff)) = 0 ∧
        PowerSeries.coeff 1 (formalD (PowerSeries.mk scalarFormalCoeff)) = 0
      exact ⟨coeff_formalD_zero _, by
        simpa using coeff_formalD_succ (PowerSeries.mk scalarFormalCoeff) 0⟩
  · apply (formal_equation_iff _).mpr
    rw [borelNormalFormal_forward]
    funext i
    fin_cases i
    · rfl
    · have h := (scalar_coefficients_iff_equation scalarFormalCoeff).mp
        scalarFormalCoeff_spec
      change formalD (formalD (PowerSeries.mk scalarFormalCoeff)) = _
      rw [h.2.2]
      simp [formalNativeRHS]
      ring

theorem piNormalFormalSolution_unique
    (Y : Fin 2 → PowerSeries ℂ) (hY : NormalFormalSolution Y) :
    Y = borelNormalFormal := by
  let U := formalMatrix.mulVec Y
  let F := U 0
  let c : ℕ → ℂ := fun n => PowerSeries.coeff n F
  have hmk : PowerSeries.mk c = F := by
    ext n
    simp [c]
  have hinit := formal_mulVec_initial formalMatrix Y hY.1
  have hODE := (formal_equation_iff Y).mp hY.2
  have hfirst := congrFun hODE 0
  change formalD F = U 1 at hfirst
  have hsecond := congrFun hODE 1
  change formalD (U 1) = F - PowerSeries.X * U 1 +
    C (392 / 625 : ℂ) * PowerSeries.X ^ 4 + C (1 / 2 : ℂ) * F ^ 2 at hsecond
  rw [← hfirst] at hsecond
  have hscalar : formalD (formalD F) = F - PowerSeries.X * formalD F + 
      C (1 / 2 : ℂ) * F ^ 2 + C (392 / 625 : ℂ) * PowerSeries.X ^ 4 := by
    rw [hsecond]
    ring
  have hc : ScalarFormalCoefficients c := by
    apply (scalar_coefficients_iff_equation c).mpr
    refine ⟨(hinit 0).1, (hinit 0).2, ?_⟩
    simpa only [hmk] using hscalar
  have heqc : c = scalarFormalCoeff :=
    scalarFormalCoeff_unique c hc
  have hF : F = PowerSeries.mk scalarFormalCoeff := by
    rw [← hmk, heqc]
  have hU : U = ![PowerSeries.mk scalarFormalCoeff,
      formalD (PowerSeries.mk scalarFormalCoeff)] := by
    funext i
    fin_cases i
    · exact hF
    · exact hfirst.symm.trans (congrArg formalD hF)
  calc
    Y = formalInverse.mulVec U := by
      simp only [U, Matrix.mulVec_mulVec, formal_inverse_mul, Matrix.one_mulVec]
    _ = borelNormalFormal := by
      rw [hU]
      rfl


lemma scalarFormalCoeff_small (n : ℕ) (hn : n ≤ 3) : scalarFormalCoeff n = 0 := by
  have h2 := integratedCoefficient_even 2 (by omega)
  interval_cases n <;> norm_num [scalarFormalCoeff, integratedCoefficient_zero,
    integratedCoefficient_one, h2]

lemma coeff_scalarFormal_small (n : ℕ) (hn : n ≤ 3) :
    PowerSeries.coeff n scalarFormalSeries = 0 := by
  simpa only [scalarFormalSeries, coeff_mk] using scalarFormalCoeff_small n hn

lemma coeff_scalarFormal_four : PowerSeries.coeff 4 scalarFormalSeries = -392 / 625 := by
  norm_num [scalarFormalSeries, scalarFormalCoeff, integratedCoefficient_three]

lemma coeff_D_scalar_small (n : ℕ) (hn : n ≤ 4) :
    PowerSeries.coeff n (formalD scalarFormalSeries) = 0 := by
  cases n with
  | zero => exact coeff_formalD_zero _
  | succ n => rw [coeff_formalD_succ, coeff_scalarFormal_small n (by omega), mul_zero]

lemma coeff_mul_of_vanish_lt (F G : PowerSeries ℂ) (n : ℕ)
    (hG : ∀ k, k < n → PowerSeries.coeff k G = 0) :
    PowerSeries.coeff n (F * G) = PowerSeries.coeff 0 F * PowerSeries.coeff n G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  have hs : (∑ j ∈ Finset.range n,
      PowerSeries.coeff (j + 1) F * PowerSeries.coeff (n - (j + 1)) G) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjn := Finset.mem_range.mp hj
    rw [hG _ (by omega), mul_zero]
  simp only [hs, zero_add, Nat.sub_zero]

theorem borelNormalFormal_small (n : ℕ) (hn : n ≤ 3) (i : Fin 2) :
    PowerSeries.coeff n (borelNormalFormal i) = 0 := by
  have hs : ∀ k, k ≤ n → PowerSeries.coeff k scalarFormalSeries = 0 :=
    fun k hk => coeff_scalarFormal_small k (hk.trans hn)
  have hd : ∀ k, k ≤ n → PowerSeries.coeff k (formalD scalarFormalSeries) = 0 :=
    fun k hk => coeff_D_scalar_small k (by omega)
  simp only [borelNormalFormal, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [map_add, coeff_mul_of_vanish_lt _ _ n (fun k hk => hs k hk.le),
    coeff_mul_of_vanish_lt _ _ n (fun k hk => hd k hk.le), hs n le_rfl, hd n le_rfl]
  ring

theorem borelNormalFormal_four (i : Fin 2) :
    PowerSeries.coeff 4 (borelNormalFormal i) = -392 / 625 := by
  have hs : ∀ k, k < 4 → PowerSeries.coeff k scalarFormalSeries = 0 :=
    fun k hk => coeff_scalarFormal_small k (by omega)
  have hd : ∀ k, k < 4 → PowerSeries.coeff k (formalD scalarFormalSeries) = 0 :=
    fun k hk => coeff_D_scalar_small k hk.le
  have hA : PowerSeries.coeff 0 (formalInverse i 0) = 1 := by
    fin_cases i <;> norm_num [formalInverse, formalDen, coeff_zero_eq_constantCoeff, map_ofNat]
  simp only [borelNormalFormal, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [map_add, coeff_mul_of_vanish_lt _ _ 4 hs, coeff_mul_of_vanish_lt _ _ 4 hd,
    coeff_D_scalar_small 4 le_rfl, mul_zero, add_zero, hA, one_mul, coeff_scalarFormal_four]

end WP.Analysis.PainleveNativeNormalAsymptotic
