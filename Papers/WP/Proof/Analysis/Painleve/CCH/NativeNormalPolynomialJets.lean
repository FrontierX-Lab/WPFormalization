import Papers.WP.Proof.Analysis.Painleve.CCH.NativeNormalFormalBorel

/-! The formal inverse is the Taylor series of the exact original inverse
matrix. Finite actual scalar jets have the fixed formal normal coefficients. -/
noncomputable section
namespace WP.Analysis.PainleveNativeNormalAsymptotic
open PowerSeries PainleveNativeParameter PainleveBorel

def scalarTrunc (N : ℕ) (q : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), scalarFormalCoeff n * q ^ n

def scalarTruncFormal (N : ℕ) : PowerSeries ℂ :=
  ∑ n ∈ Finset.range (N + 1), C (scalarFormalCoeff n) * PowerSeries.X ^ n

def normalJet (N : ℕ) (q : ℂ) : Fin 2 → ℂ :=
  (piNormalInverse q).mulVec ![scalarTrunc N q, -(q ^ 2 * deriv (scalarTrunc N) q)]

def normalJetFormal (N : ℕ) : Fin 2 → PowerSeries ℂ :=
  formalInverse.mulVec ![scalarTruncFormal N, formalD (scalarTruncFormal N)]

def SameJet (N : ℕ) (F G : PowerSeries ℂ) : Prop :=
  ∀ n : ℕ, n ≤ N → PowerSeries.coeff n F = PowerSeries.coeff n G

lemma scalarTrunc_analyticAt (N : ℕ) (q : ℂ) : AnalyticAt ℂ (scalarTrunc N) q := by
  unfold scalarTrunc
  apply Finset.analyticAt_fun_sum
  intro n _
  exact analyticAt_const.mul (analyticAt_id.pow n)

lemma taylor_finite_polynomial (a : ℕ → ℂ) (M : ℕ) :
    taylor (fun q => ∑ n ∈ Finset.range M, a n * q ^ n) =
      ∑ n ∈ Finset.range M, C (a n) * PowerSeries.X ^ n := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp only [Finset.sum_range_succ]
    have ha : AnalyticAt ℂ (fun q => ∑ n ∈ Finset.range M, a n * q ^ n) 0 := by
      apply Finset.analyticAt_fun_sum
      intro n _
      exact analyticAt_const.mul (analyticAt_id.pow n)
    rw [taylor_add (f := fun q => ∑ n ∈ Finset.range M, a n * q ^ n)
      (g := fun q => a M * q ^ M) ha (by fun_prop), ih,
      taylor_const_mul, taylor_pow (f := fun q : ℂ => q) analyticAt_id, taylor_id]

lemma taylor_scalarTrunc (N : ℕ) : taylor (scalarTrunc N) = scalarTruncFormal N :=
  taylor_finite_polynomial scalarFormalCoeff (N + 1)

lemma scalarTrunc_sameJet (N : ℕ) : SameJet N (scalarTruncFormal N) scalarFormalSeries := by
  intro n hn
  simp [scalarTruncFormal, scalarFormalSeries, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow, show n < N + 1 by omega]

lemma SameJet.add {N : ℕ} {F G P Q : PowerSeries ℂ}
    (hF : SameJet N F G) (hP : SameJet N P Q) : SameJet N (F + P) (G + Q) := by
  intro n hn
  simp only [map_add, hF n hn, hP n hn]

lemma SameJet.mul_left {N : ℕ} {F G : PowerSeries ℂ} (h : SameJet N F G)
    (A : PowerSeries ℂ) : SameJet N (A * F) (A * G) := by
  intro n hn
  rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k _
  rw [h (n - k) ((Nat.sub_le _ _).trans hn)]

lemma SameJet.formalD {N : ℕ} {F G : PowerSeries ℂ} (h : SameJet N F G) :
    SameJet N (formalD F) (formalD G) := by
  intro n hn
  cases n with
  | zero => rw [coeff_formalD_zero, coeff_formalD_zero]
  | succ n => rw [coeff_formalD_succ, coeff_formalD_succ, h n (by omega)]

lemma normalJetFormal_sameJet (N : ℕ) (i : Fin 2) :
    SameJet N (normalJetFormal N i) (borelNormalFormal i) := by
  simp only [normalJetFormal, borelNormalFormal, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ((scalarTrunc_sameJet N).mul_left _).add
    ((scalarTrunc_sameJet N).formalD.mul_left _)

lemma inverse_entry_analyticAt (i k : Fin 2) :
    AnalyticAt ℂ (fun q => piNormalInverse q i k) 0 := by
  fin_cases i <;> fin_cases k <;>
    simp only [piNormalInverse, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals fun_prop (disch := norm_num)

lemma taylor_den_inverse :
    taylor (fun q : ℂ => ((16 : ℂ) + q ^ 2)⁻¹) = formalDen⁻¹ := by
  rw [taylor_inv (f := fun q : ℂ => 16 + q ^ 2) (by fun_prop) (by norm_num),
    taylor_add (f := fun _ : ℂ => 16) (g := fun q => q ^ 2) (by fun_prop) (by fun_prop),
    taylor_const, taylor_pow (f := fun q : ℂ => q) analyticAt_id, taylor_id]
  rfl

lemma taylor_linear_den (a b : ℂ) :
    taylor (fun q : ℂ => 4 * (a + b * q) / (16 + q ^ 2)) =
      C 4 * (C a + C b * PowerSeries.X) * formalDen⁻¹ := by
  have he : (fun q : ℂ => 4 * (a + b * q) / (16 + q ^ 2)) =
      (fun q => 4 * (a + b * q) * (16 + q ^ 2)⁻¹) := by funext q; ring
  rw [he, taylor_mul (f := fun q : ℂ => 4 * (a + b * q))
    (g := fun q => (16 + q ^ 2)⁻¹) (by fun_prop) (by fun_prop (disch := norm_num)),
    taylor_const_mul, taylor_add (f := fun _ => a) (g := fun q : ℂ => b * q)
      (by fun_prop) (by fun_prop),
    taylor_const, taylor_const_mul, taylor_id, taylor_den_inverse]

lemma taylor_actual_inverse (i k : Fin 2) :
    taylor (fun q => piNormalInverse q i k) = formalInverse i k := by
  fin_cases i <;> fin_cases k
  · convert taylor_linear_den 4 (-1) using 1 <;>
      simp [piNormalInverse, formalInverse, map_ofNat] <;> tauto
  · have h := taylor_linear_den (-4) (-1)
    convert h using 1 <;>
      simp only [piNormalInverse, formalInverse, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat, map_neg, map_one, neg_mul,
        one_mul] <;>
      first | tauto | ring
  · convert taylor_linear_den 4 1 using 1 <;>
      simp [piNormalInverse, formalInverse, map_ofNat]
  · convert taylor_linear_den 4 (-1) using 1 <;>
      simp [piNormalInverse, formalInverse, map_ofNat] <;> tauto

lemma normalJet_analyticAt (N : ℕ) (i : Fin 2) :
    AnalyticAt ℂ (fun q => normalJet N q i) 0 := by
  simp only [normalJet, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ((inverse_entry_analyticAt i 0).mul (scalarTrunc_analyticAt N 0)).add
    ((inverse_entry_analyticAt i 1).mul
      (((analyticAt_id.pow 2).mul (scalarTrunc_analyticAt N 0).deriv).neg))

lemma taylor_formalD (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    taylor (fun q => -(q ^ 2 * deriv f q)) = formalD (taylor f) := by
  rw [show (fun q => -(q ^ 2 * deriv f q)) =
    (fun q => (-1 : ℂ) * (q ^ 2 * deriv f q)) by funext q; ring]
  rw [taylor_const_mul, taylor_mul (f := fun q : ℂ => q ^ 2) (g := deriv f)
    (by fun_prop) hf.deriv, taylor_pow (f := fun q : ℂ => q) analyticAt_id,
    taylor_id, taylor_deriv]
  simp only [formalD, map_neg, map_one, neg_one_mul]

lemma taylor_normalJet (N : ℕ) (i : Fin 2) :
    taylor (fun q => normalJet N q i) = normalJetFormal N i := by
  simp only [normalJet, normalJetFormal, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [taylor_add (f := fun q => piNormalInverse q i 0 * scalarTrunc N q)
      (g := fun q => piNormalInverse q i 1 * -(q ^ 2 * deriv (scalarTrunc N) q))
      ((inverse_entry_analyticAt i 0).mul (scalarTrunc_analyticAt N 0))
      ((inverse_entry_analyticAt i 1).mul
        (((analyticAt_id.pow 2).mul (scalarTrunc_analyticAt N 0).deriv).neg)),
    taylor_mul (f := fun q => piNormalInverse q i 0) (g := scalarTrunc N)
      (inverse_entry_analyticAt i 0) (scalarTrunc_analyticAt N 0),
    taylor_mul (f := fun q => piNormalInverse q i 1)
      (g := fun q => -(q ^ 2 * deriv (scalarTrunc N) q))
      (inverse_entry_analyticAt i 1)
      (((analyticAt_id.pow 2).mul (scalarTrunc_analyticAt N 0).deriv).neg),
    taylor_actual_inverse, taylor_actual_inverse, taylor_formalD _ (scalarTrunc_analyticAt N 0),
    taylor_scalarTrunc]

theorem normalJet_coefficient (N n : ℕ) (hn : n ≤ N) (i : Fin 2) :
    WP.coeff (fun q => normalJet N q i) n = PowerSeries.coeff n (borelNormalFormal i) := by
  rw [← taylor_coeff, taylor_normalJet]
  exact normalJetFormal_sameJet N i n hn

end WP.Analysis.PainleveNativeNormalAsymptotic
