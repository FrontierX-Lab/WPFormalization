import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspRadon
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.SmoothQuadratic

/-! The three original fixed-order weighted distributions used in
Appendix K, on one canonical coefficient and positive Radon realization. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Filter MeasureTheory Polynomial Set TopologicalSpace
open scoped Topology Distributions
universe u v w

namespace WP.V5.Spectral.ActualDistribution
open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving
open NormalSourceMean ActualMeanCorrection

local notation "RealDistribution" => Distribution (⊤ : Opens ℝ) ℝ ⊤

/-- All cusp-count weighted distributions have a single closed multiplier
support and the actual order `2D₀+2`. The three coefficient distributions
are their literal linear combinations, including the positive second
difference and its action on the smooth quotient test. -/
theorem original_moving_weighted_distribution_inputs {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump) :
    ∃ (d : HuangPolynomialData G H A b) (V : ActualExceptionalRealization G H A b)
      (K : ℕ → RealDistribution) (K₀ K₁ T₂ : RealDistribution),
      let a := huangMultiplierA b
      let E := V.extension
      E.exponent = d.degreeExponent ∧
      (∀ n, 1 ≤ n →
        (∀ φ : RealTest, K n φ = E.functional n φ) ∧
        Distribution.dsupport (fun φ : RealTest => K n φ) ⊆ Icc 0 a ∧
        (∀ φ : RealTest, ∀ e : ℝ, JetBound (2*d.degreeExponent+2) a φ e →
          |K n φ| ≤ E.normConstant*(n+1:ℝ)^2*e) ∧
        (∀ p : Polynomial ℝ, ∀ φ : RealTest,
          (∀ t ∈ Icc 0 a, (φ : ℝ → ℝ) =ᶠ[𝓝 t] (fun y => p.eval y)) →
          K n φ = huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p))) ∧
        ∀ (U : RealDistribution) (m : ℕ) (C : ℝ),
          (∀ φ : RealTest, ∀ e : ℝ, JetBound m a φ e → |U φ| ≤ C*e) →
          (∀ p : Polynomial ℝ, ∀ φ : RealTest,
            (∀ t ∈ Icc 0 a, (φ : ℝ → ℝ) =ᶠ[𝓝 t] (fun y => p.eval y)) →
            U φ = huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p))) →
          U = K n) ∧
      K₀ = (3 : ℝ) • K 1 - (3 : ℝ) • K 2 + K 3 ∧
      K₁ = (3 : ℝ) • K 2 - (2 : ℝ) • K 1 - K 3 ∧
      T₂ = K 3 - (2 : ℝ) • K 2 + K 1 ∧
      (∀ n, 1 ≤ n → K n = K₀ + (n : ℝ) • K₁ + (Nat.choose n 2 : ℝ) • T₂) ∧
      (∀ U ∈ ({K₀,K₁,T₂} : Set RealDistribution),
        Distribution.dsupport (fun φ : RealTest => U φ) ⊆ Icc 0 a ∧
        ∀ φ : RealTest, ∀ e : ℝ, JetBound (2*d.degreeExponent+2) a φ e →
          |U φ| ≤ 55*E.normConstant*e) ∧
      (∀ φ : RealTest, tsupport (φ : ℝ → ℝ) ⊆ Ioi 1 →
        Integrable (fun x : AboveOne => x.val*φ x.val) V.eta ∧
        T₂ φ = ∫ x : AboveOne, x.val*φ x.val ∂V.eta) ∧
      (∀ ψ : RealTest, tsupport (ψ : ℝ → ℝ) ⊆ Ioi 1 →
        ∃ ξ : RealTest, (∀ x, ξ x = ψ x/x) ∧
          Integrable (fun x : AboveOne => ψ x.val) V.eta ∧
          T₂ ξ = ∫ x : AboveOne, ψ x.val ∂V.eta) := by
  classical
  obtain ⟨d₀⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨V₀⟩ := exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S R b d₀
  obtain ⟨d,V,hOrder⟩ := actual_huang_common_order_of_realization d₀ V₀
  let a := huangMultiplierA b
  let E := V.extension
  change E.exponent = d.degreeExponent at hOrder
  choose U hU hS hB hP hUnique using original_fixed_cusp_weighted_distribution G H A B W D b E
  let K (n : ℕ) : RealDistribution := if hn : 1 ≤ n then U n hn else 0
  have hDef (n : ℕ) (hn : 1 ≤ n) : K n = U n hn := dite_eq_left hn
  have hK (n : ℕ) (hn : 1 ≤ n) (φ : RealTest) : K n φ = E.functional n φ :=
    congrArg (fun L : RealDistribution => L φ) (hDef n hn) |>.trans (hU n hn φ)
  let K₀ : RealDistribution := (3 : ℝ) • K 1 - (3 : ℝ) • K 2 + K 3
  let K₁ : RealDistribution := (3 : ℝ) • K 2 - (2 : ℝ) • K 1 - K 3
  let T₂ : RealDistribution := K 3 - (2 : ℝ) • K 2 + K 1
  have hK₀ (φ : RealTest) : K₀ φ = 3*E.functional 1 φ-3*E.functional 2 φ+E.functional 3 φ := by
    change 3*K 1 φ-3*K 2 φ+K 3 φ = _
    rw [hK 1 le_rfl,hK 2 (by decide),hK 3 (by decide)]
  have hK₁ (φ : RealTest) : K₁ φ = 3*E.functional 2 φ-2*E.functional 1 φ-E.functional 3 φ := by
    change 3*K 2 φ-2*K 1 φ-K 3 φ = _
    rw [hK 1 le_rfl,hK 2 (by decide),hK 3 (by decide)]
  have hT₂ (φ : RealTest) : T₂ φ = E.functional 3 φ-2*E.functional 2 φ+E.functional 1 φ := by
    change K 3 φ-2*K 2 φ+K 1 φ = _
    rw [hK 1 le_rfl,hK 2 (by decide),hK 3 (by decide)]
  have hWeighted (φ : RealTest) (hφ : tsupport (φ : ℝ → ℝ) ⊆ Ioi 1) :
      Integrable (fun x : AboveOne => x.val*φ x.val) V.eta ∧
        T₂ φ = ∫ x : AboveOne, x.val*φ x.val ∂V.eta := by
    rw [hT₂]
    exact V.weighted φ ⟨φ.contDiff,φ.hasCompactSupport,hφ⟩
  refine ⟨d,V,K,K₀,K₁,T₂,hOrder,?_,rfl,rfl,rfl,?_,?_,hWeighted,?_⟩
  · intro n hn
    rw [hDef n hn,← hOrder]
    exact ⟨hU n hn,hS n hn,hB n hn,hP n hn,hUnique n hn⟩
  · intro n hn
    ext φ
    change K n φ = K₀ φ + (n : ℝ)*K₁ φ + (Nat.choose n 2 : ℝ)*T₂ φ
    rw [hK n hn,hK₀,hK₁,hT₂]
    exact actual_cusp_quadratic_smooth G H A B W D b E φ φ.contDiff n hn
  · intro L hL
    have hVan (φ : RealTest) (hφ : tsupport φ ⊆ (Icc 0 a)ᶜ) (n : ℕ) (hn : 1 ≤ n) :
        E.functional n φ = 0 := actual_extension_test_vanishes G H A B W D b E n hn φ hφ
    have hCombination (φ : RealTest) :
        L φ = K₀ φ ∨ L φ = K₁ φ ∨ L φ = T₂ φ := by
      rcases (Set.mem_insert_iff.mp hL) with h | h
      · exact Or.inl (by rw [h])
      · rcases (Set.mem_insert_iff.mp h) with h | h
        · exact Or.inr (Or.inl (by rw [h]))
        · exact Or.inr (Or.inr (by rw [Set.mem_singleton_iff.mp h]))
    refine ⟨?_,?_⟩
    · have hv : Distribution.IsVanishingOn (fun φ : RealTest => L φ) (Icc 0 a)ᶜ := by
        intro φ hφ
        change L φ = 0
        rcases hCombination φ with h | h | h
        all_goals
          rw [h]
          simp only [hK₀,hK₁,hT₂,hVan φ hφ 1 (by decide),hVan φ hφ 2 (by decide),
            hVan φ hφ 3 (by decide),mul_zero,sub_zero,add_zero]
      intro x hx
      exact (Distribution.mem_dsupport_iff x).mp hx (Icc 0 a) hv isClosed_Icc
    · intro φ e he
      have he' : JetBound (2*E.exponent+2) a φ e := by simpa only [hOrder] using he
      have hCoefficient (n : ℕ) (hn : 1 ≤ n) := ActualResponse.actual_extension_jet_bound
        G H A B W D b E n hn φ φ.contDiff e he'
      have h₁ := abs_le.mp (hCoefficient 1 le_rfl)
      have h₂ := abs_le.mp (hCoefficient 2 (by decide))
      have h₃ := abs_le.mp (hCoefficient 3 (by decide))
      have hn : 0 ≤ E.normConstant*e := mul_nonneg E.normConstant_nonneg he.1
      norm_num at h₁ h₂ h₃
      rcases hCombination φ with h | h | h
      all_goals
        rw [h]
        simp only [hK₀,hK₁,hT₂]
        apply abs_le.mpr
        constructor <;> nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hn]
  · intro ψ hψ
    let f := testQuotient ψ
    have hf : ExceptionalTest f := testQuotient_exceptional ψ ⟨ψ.contDiff,ψ.hasCompactSupport,hψ⟩
    let ξ : RealTest := ⟨f,hf.1,hf.2.1,subset_univ _⟩
    have hNumerator (x : AboveOne) : x.val*ξ x.val = ψ x.val :=
      congrFun (testQuotient_cancel ψ ⟨ψ.contDiff,ψ.hasCompactSupport,hψ⟩) x.val
    obtain ⟨hIntegrable,hIntegral⟩ := hWeighted ξ hf.2.2
    exact ⟨ξ,fun _ => rfl,by simpa only [hNumerator] using hIntegrable,
      by simpa only [hNumerator] using hIntegral⟩

end WP.V5.Spectral.ActualDistribution
