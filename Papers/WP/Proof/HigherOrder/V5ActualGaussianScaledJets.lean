import Papers.WP.Proof.HigherOrder.V5GaussianJetScaling
import Papers.WP.Proof.Analysis.V5NormalizedRadius.NormalizedRadiusProof
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Stage1.NormalizedRadius Set

def gaussianActionJet (x:ℝ) (n:ℕ) : ℝ :=
  if n=0 then 0 else ((euler^[n+2]) extractionS x)/
    ((n+2).factorial*(Real.sqrt (euler Psi x))^(n+2))

def gaussianAmplitudeJet (p:ℕ) (x:ℝ) (n:ℕ) : ℝ :=
  if n=0 then 0 else ((euler^[n]) (fun x=>Real.log (extractionB p x)) x)/
    (n.factorial*(Real.sqrt (euler Psi x))^n)

lemma extraction_log_two_monomials (p:ℕ) (x:ℝ) :
    extractionLogPolynomial p x=twoMonomialLog (gaussianActionJet x) (gaussianAmplitudeJet p x) := by
  funext n
  by_cases hn:n=0  <;> simp [extractionLogPolynomial,twoMonomialLog,gaussianActionJet,gaussianAmplitudeJet,hn]

lemma extraction_exp_finite_jets (p N:ℕ) (x:ℝ) :
    extractionExpPolynomial p x N=finitePolynomialJetExp
      (twoMonomialLog (gaussianActionJet x) (gaussianAmplitudeJet p x)) N := by
  rw [←extraction_log_two_monomials]
  rfl

lemma sqrt_weighted_negative_power (M:ℝ) (hM:0 < M) (n:ℕ) :
    (Real.sqrt M)^n*Real.rpow M (-(n:ℝ)/2)=1 := by
  rw [Real.sqrt_eq_rpow,Real.rpow_eq_pow,←Real.rpow_mul_natCast hM.le,
    ←Real.rpow_add hM]
  have he:(1/2:ℝ)*(n:ℝ)+(-(n:ℝ)/2)=0 := by ring
  rw [he,Real.rpow_zero]

lemma negative_nat_rpow_eq_div (c:ℝ) (n:ℕ) : Real.rpow c (-(n:ℝ))=1/c^n := by
  simp only [Real.rpow_eq_pow,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,one_div]

lemma weighted_division_bound (M σ a C B:ℝ) (m n f:ℕ)
    (hM:0 < M) (hσ:0 < σ) (hf:0 < f) (_hC:0 ≤ C) (_hB:0 ≤ B)
    (hb:|a|/σ^m  ≤  C*(f:ℝ)*B*Real.rpow M (-(n:ℝ)/2)) :
    |(Real.sqrt M)^n*(a/((f:ℝ)*σ^m))| ≤ C*B := by
  have hfR:(0:ℝ) < f := by exact_mod_cast hf
  have hweight:0 ≤ (Real.sqrt M)^n := by positivity
  have he : |(Real.sqrt M)^n*(a/((f:ℝ)*σ^m))|=
      ((Real.sqrt M)^n/(f:ℝ))*(|a|/σ^m) := by
    rw [abs_mul,abs_of_nonneg hweight,abs_div,abs_mul,
      abs_of_pos hfR,abs_of_pos (pow_pos hσ _)]
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hb (div_nonneg hweight hfR.le)
  have hcancel := sqrt_weighted_negative_power M hM n
  apply hh.trans_eq
  calc
    _ = (C*B)*((Real.sqrt M)^n*Real.rpow M (-(n:ℝ)/2)) := by field_simp
    _ = C*B := by rw [hcancel,mul_one]

lemma actual_gaussian_scaled_jets (p:ℕ) (hp:1 ≤ p) :
    ∃ c C:ℝ, 0 < c ∧ 0 < C ∧ ∀ x∈Ioo (0:ℝ) xCritical, ∀ n:ℕ,
      |(Real.sqrt (min 1 (Psi x)))^n*gaussianActionJet x n| ≤ C/c^n ∧
      |(Real.sqrt (min 1 (Psi x)))^n*gaussianAmplitudeJet p x n| ≤ C/c^n := by
  obtain ⟨c0,c,C,hc0,hc,hC,hdata⟩ := normalized_radius_proved p hp
  refine ⟨c,C,hc,hC,?_⟩
  intro x hx n
  have hmean:0 < Psi x := actual_mean_pos x hx
  have hM:0 < min 1 (Psi x) := lt_min zero_lt_one hmean
  have hσ:0 < Real.sqrt (euler Psi x) := Real.sqrt_pos.mpr
    (mul_pos hx.1 (WP.Analysis.Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩))
  obtain ⟨_hdisks,_hS,_hB,hscale⟩ := hdata x hx
  have hs := hscale 1 le_rfl
  dsimp only at hs
  simp only [one_mul] at hs
  by_cases hn:n=0
  · subst n
    simp only [gaussianActionJet,gaussianAmplitudeJet,ite_true,mul_zero,abs_zero,pow_zero,div_one]
    exact ⟨hC.le,hC.le⟩
  have hna := (hs.1 (n+2) (by omega)).1.trans (hs.1 (n+2) (by omega)).2
  have hnb := (hs.2 n (by omega)).1.trans (hs.2 n (by omega)).2
  have hex:2-((n+2:ℕ):ℝ)=-(n:ℝ) := by push_cast;ring
  have hex2:1-((n+2:ℕ):ℝ)/2=-(n:ℝ)/2 := by push_cast;ring
  rw [hex,hex2,negative_nat_rpow_eq_div] at hna
  have hna' : |((euler^[n+2]) extractionS) x|/(Real.sqrt (euler Psi x))^(n+2)  ≤ 
      C*((n+2).factorial:ℝ)*(1/c^n)*Real.rpow (min 1 (Psi x)) (-(n:ℝ)/2) := by
    simpa only [one_mul] using hna
  have hnb' : |((euler^[n]) (fun t=>Real.log (extractionB p t))) x|/(Real.sqrt (euler Psi x))^n  ≤ 
      C*(n.factorial:ℝ)*(1/c^n)*Real.rpow (min 1 (Psi x)) (-(n:ℝ)/2) := by
    convert hnb using 1; ring
  constructor
  · simp only [gaussianActionJet,ite_eq_right hn]
    exact (weighted_division_bound _ _ _ C (1/c^n) (n+2) n (n+2).factorial hM hσ
      (Nat.factorial_pos _) hC.le (by positivity) hna').trans_eq (by ring)
  · simp only [gaussianAmplitudeJet,ite_eq_right hn]
    exact (weighted_division_bound _ _ _ C (1/c^n) n n n.factorial hM hσ
      (Nat.factorial_pos _) hC.le (by positivity) hnb').trans_eq (by ring)
end WP.HigherOrder.V5
