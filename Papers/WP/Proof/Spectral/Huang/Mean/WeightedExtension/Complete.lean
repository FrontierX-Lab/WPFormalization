import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.CoefficientBounds
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.PolynomialDictionary

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.WeightedExtension
open WP.External CriticalCountProof CriticalMeanProof Set Polynomial
open WP.V5.Task2.CriticalMoving

/-- Data/proof-separated analytic construction. F is an ordinary family of
polynomial linear maps; its proved degree/supremum control is the sole analytic
hypothesis. This generic helper is not a whole paper/source association. -/
theorem finite_order_extension (a : ℝ) (ha : 0<a) (D : ℕ) (M : ℝ) (hM : 0≤M)
    (F : ℕ → Polynomial ℝ →ₗ[ℝ] ℝ)
    (bound : ∀ n : ℕ,1≤n → ∀ (Q : ℕ) (p : Polynomial ℝ) (Z : ℝ),1≤Q →
      (Polynomial.X*p).natDegree≤Q → 0≤Z → (∀ x∈Icc 0 a,|p.eval x|≤Z) →
        |F n p|≤M*(n+1:ℝ)^2*(Q:ℝ)^(2*D)*Z) :
    ∃ N : ℝ,0≤N ∧
      (∀ n : ℕ,1≤n → ∀ p : Polynomial ℝ,extension a (F n) (fun x => p.eval x)=F n p) ∧
      ∀ n : ℕ,1≤n → ∀ (φ χ : ℝ → ℝ) (Z : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) χ →
        JetBound (2*(D+1)+2) a (fun x => φ x-χ x) Z →
        |extension a (F n) φ-extension a (F n) χ|≤N*(n+1:ℝ)^2*Z := by
  obtain ⟨C,hC,rate⟩ := uniform_approximation_rate a ha (2*D)
  let ZC : ℝ := (C+1)+2*2^(2*D+1)*C
  have hZC : 0≤ZC := by dsimp [ZC];positivity
  refine ⟨M*ZC,mul_nonneg hM hZC,?_,?_⟩
  · intro n hn p
    exact extension_polynomial a ha (2*D) C hC rate (M*(n+1:ℝ)^2)
      (mul_nonneg hM (sq_nonneg _)) (F n) (bound n hn) p
  · intro n hn φ χ Z hφ hχ hj
    have hj' : JetBound (2*D+4) a (fun x => φ x-χ x) Z := by
      have hR : 2*(D+1)+2=2*D+4 := by omega
      simpa only [hR] using hj
    have hN := derivativeNorm_le_jet a ha.le (2*D+4) (fun x => φ x-χ x) Z hj'
    have he := extension_bound a ha (2*D) C hC rate (M*(n+1:ℝ)^2)
      (mul_nonneg hM (sq_nonneg _)) (F n) (bound n hn) (fun x => φ x-χ x) (hφ.sub hχ)
    rw [extension_sub a ha (2*D) C hC rate (M*(n+1:ℝ)^2)
      (mul_nonneg hM (sq_nonneg _)) (F n) (bound n hn) φ χ hφ hχ] at he
    refine he.trans ?_
    calc
      _ ≤ (M*(n+1:ℝ)^2)*ZC*Z := mul_le_mul_of_nonneg_left hN
        (mul_nonneg (mul_nonneg hM (sq_nonneg _)) hZC)
      _ = (M*ZC)*(n+1:ℝ)^2*Z := by ring

/-- An actual dyadic construction of the old weighted extension certificate.
The old coefficient-norm/expansion suppliers remain explicit proof dependencies;
this theorem does not approve their source applicability or create a new input. -/
theorem weighted_extension_constructed {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump) :
    Nonempty (SourceWeightedExtension G H A b) := by
  obtain ⟨D,_hD,M,hM,hbound⟩ := actual_degree_bound G H A b
  let a := huangMultiplierA b
  have ha : 0<a := by dsimp [a];linarith [bump_multiplier_gt_one b]
  obtain ⟨N,hN,hp,hc⟩ := finite_order_extension a ha D M hM
    (coefficientLinear G H A b) hbound
  exact ⟨{
    exponent := D+1
    exponent_pos := by omega
    normConstant := N
    normConstant_nonneg := hN
    functional := fun n f => extension a (coefficientLinear G H A b n) f
    polynomial := fun n hn p => (hp n hn p).trans (coefficientLinear_apply G H A b n p)
    continuity := hc
  }⟩

end WP.V5.Spectral.WeightedExtension
