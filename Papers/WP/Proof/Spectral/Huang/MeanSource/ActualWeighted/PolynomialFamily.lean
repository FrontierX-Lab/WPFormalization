import Papers.WP.Proof.External.Classical.HuangActualExpansion
import Papers.WP.Proof.External.Classical.HuangActualCoefficientNorm
import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests
import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialOrbitalLinear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.ActualSourceWeighted
open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof Polynomial Set

/-- Pure coefficient uniqueness/linearity for any genuine original expansion.
This internal lemma assumes the explicitly given expansion as a proof argument;
it does not license a new input or select a canonical expansion witness. -/
theorem polynomial_linear_family_of_expansion {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (κ : HuangCoefficients) (C : ℕ)
    (hExp : OriginalOrbitalExpansion G H κ C) (b : HuangBump) :
    ∃ F : ℕ→Polynomial ℝ→ₗ[ℝ] ℝ, ∀ n : ℕ, ∀ p : Polynomial ℝ,
      F n p=κ 1 n (huangPolynomialTest b (Polynomial.X*p)) := by
  obtain ⟨L,T,_hL,_hT,_ha,ht⟩ := actual_bump_tests b
  let F : ℕ→Polynomial ℝ→ₗ[ℝ] ℝ := fun n =>
    (orbitalCoefficientLinear G H A κ C n hExp 1).comp
      ((polynomialTestInSpace b L T ht).comp (LinearMap.mulLeft ℝ (Polynomial.X : Polynomial ℝ)))
  have hF (n : ℕ) (p : Polynomial ℝ) :
      F n p=κ 1 n (huangPolynomialTest b (Polynomial.X*p)) := by
    change orbitalCoefficientLinear G H A κ C n hExp 1
      (polynomialTestInSpace b L T ht (Polynomial.X*p))=_
    simpa only [polynomialTestInSpace_coe] using
      orbitalCoefficientLinear_apply G H A κ C n hExp 1 le_rfl
        (polynomialTestInSpace b L T ht (Polynomial.X*p))
  exact ⟨F,hF⟩

/-- A genuine polynomial linear-map family for the independent actual first
coefficient, constructed from the source expansion and asymptotic uniqueness.
The family is existential DATA: no proof-selected global map occurs in TYPE.
Its degree/supremum bound is derived from the exact approved actual norm. -/
theorem actual_polynomial_family {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump) :
    ∃ E : ℕ, 1≤E ∧ ∃ M : ℝ, 0≤M ∧ ∃ F : ℕ→Polynomial ℝ→ₗ[ℝ] ℝ,
      (∀ n : ℕ, ∀ p : Polynomial ℝ,
        F n p=huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p))) ∧
      ∀ n : ℕ, 1≤n → ∀ (Q : ℕ) (p : Polynomial ℝ) (Z : ℝ), 1≤Q →
        (Polynomial.X*p).natDegree≤Q → 0≤Z →
        (∀ x∈Icc 0 (huangMultiplierA b),|p.eval x|≤Z) →
          |F n p|≤M*(n+1 : ℝ)^2*(Q : ℝ)^(2*E)*Z := by
  obtain ⟨C,_hC,hExp⟩ := Classical.actual_source_orbital_expansion G H A B W D
  obtain ⟨F,hF⟩ := polynomial_linear_family_of_expansion G H A
    (huangCanonicalCoefficients G H A) C hExp b
  obtain ⟨C0,E,_hC0,hE,hcoeff⟩ := Classical.actual_source_coefficient_norm G H A B W D b
  let M : ℝ := (3*(C0 : ℝ))^(2*E)
  refine ⟨E,hE,M,by dsimp [M];positivity,F,hF,?_⟩
  intro n hn Q p Z hQ hdeg hZ hp
  have ha : 0≤huangMultiplierA b := by linarith [bump_multiplier_gt_one b]
  have hN : huangPolynomialNorm b p≤Z := huangPolynomialNorm_le b p Z ha ⟨hZ,hp⟩
  have hN0 : 0≤huangPolynomialNorm b p := (huangPolynomialBound_norm b p ha).1
  have hb := hcoeff 2 Q n p le_rfl hQ hn hdeg
  simp only [Nat.reduceSub,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hb
  rw [Nat.mul_comm E 2] at hb
  have hq : (1 : ℝ)≤Q := by exact_mod_cast hQ
  have hc : 0≤(C0 : ℝ) := Nat.cast_nonneg _
  have hbase : (C0 : ℝ)*((Q : ℝ)+2)≤(3*(C0 : ℝ))*(Q : ℝ) := by nlinarith
  have hpow := pow_le_pow_left₀ (by positivity : 0≤(C0 : ℝ)*((Q : ℝ)+2)) hbase (2*E)
  rw [hF n p]
  refine hb.trans ?_
  calc
    _ ≤ (n+1 : ℝ)^2*(((3*(C0 : ℝ))*(Q : ℝ))^(2*E))*Z :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) hN hN0 (by positivity)
    _ = M*(n+1 : ℝ)^2*(Q : ℝ)^(2*E)*Z := by dsimp [M];rw [mul_pow];ring

end WP.V5.Spectral.ActualSourceWeighted
