import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.CoefficientLinear

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.WeightedExtension
open WP.External CriticalCountProof Set Polynomial

/-- Honest degree/supremum control for the actual original first coefficient.
The only source input here is the already registered original coefficient bound. -/
theorem actual_degree_bound {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump) :
    ∃ D : ℕ, 1≤D ∧ ∃ M : ℝ, 0≤M ∧ ∀ n : ℕ, 1≤n →
      ∀ (Q : ℕ) (p : Polynomial ℝ) (Z : ℝ), 1≤Q →
        (Polynomial.X*p).natDegree≤Q → 0≤Z →
        (∀ x∈Icc 0 (huangMultiplierA b), |p.eval x|≤Z) →
        |coefficientLinear G H A b n p| ≤ M*(n+1:ℝ)^2*(Q:ℝ)^(2*D)*Z := by
  obtain ⟨C,D,hC,hD,h⟩ := original_coefficient_norm_exists G H A b
  let M : ℝ := (3*(C:ℝ))^(2*D)
  refine ⟨D,hD,M,by dsimp [M];positivity,?_⟩
  intro n hn Q p Z hQ hdeg hZ hp
  have ha : 0≤huangMultiplierA b := by linarith [bump_multiplier_gt_one b]
  have hN : huangPolynomialNorm b p ≤ Z := huangPolynomialNorm_le b p Z ha ⟨hZ,hp⟩
  have hN0 : 0≤huangPolynomialNorm b p := (huangPolynomialBound_norm b p ha).1
  have hb := h 2 Q n p le_rfl hQ hn hdeg
  simp only [Nat.reduceSub,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hb
  rw [Nat.mul_comm D 2] at hb
  have hq : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hc : 0≤(C:ℝ) := Nat.cast_nonneg _
  have hbase : (C:ℝ)*((Q:ℝ)+2) ≤ (3*(C:ℝ))*(Q:ℝ) := by nlinarith
  have hpow := pow_le_pow_left₀ (by positivity : 0≤(C:ℝ)*((Q:ℝ)+2)) hbase (2*D)
  rw [coefficientLinear_apply]
  refine hb.trans ?_
  calc
    _ ≤ (n+1:ℝ)^2 * (((3*(C:ℝ))*(Q:ℝ))^(2*D)) * Z :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) hN hN0 (by positivity)
    _ = M*(n+1:ℝ)^2*(Q:ℝ)^(2*D)*Z := by dsimp [M];rw [mul_pow];ring

end WP.V5.Spectral.WeightedExtension
