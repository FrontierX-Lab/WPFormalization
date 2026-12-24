import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.CommonOrder
import Papers.WP.Proof.Spectral.Huang.ActualDistribution.FixedCuspPolynomial
import Papers.WP.Proof.Spectral.Huang.ActualPrefix.MultiplierMajorant

/-! Lemma J.11 on the same canonical coefficients and multiplier interval. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Polynomial Set TopologicalSpace
open scoped Topology Distributions
universe u v w

namespace WP.V5.Spectral.ActualDistribution

open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving

/-- The fixed-n part of Huang, arXiv:2611.01477v1, Theorem 6.11 and
(6.57)–(6.58), on the already characterized actual weighted extension.
On the tested half-line the unweighted argument is exactly psi/x. -/
def FixedCuspPositiveRadon {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    {A : HuangCarrierGeometry G H} {b : HuangBump}
    (E : ActualWeightedExtension G H A b) : Prop :=
  ∃ μ : ℕ → Measure AboveOne,
    (∀ n, 1≤n → IsLocallyFiniteMeasure (μ n) ∧ Measure.Regular (μ n) ∧
      μ n {x | huangMultiplierA b < x.val}=0 ∧
      ∀ ψ : RealTest, tsupport (ψ : ℝ → ℝ) ⊆ Ioi 1 →
        Integrable (fun x : AboveOne => ψ x.val) (μ n) ∧
        E.functional n (fun x => ψ x/x) = ∫ x : AboveOne, ψ x.val ∂μ n) ∧
    ∀ t : ℝ, 1<t → t≤huangMultiplierA b → ∃ C : ℝ, 0≤C ∧
      ∀ n, 1≤n → (μ n).real {x | t≤x.val ∧ x.val≤huangMultiplierA b} ≤ C*(n+1:ℝ)^2

private theorem normalized_test_div (ψ : RealTest)
    (hψ : tsupport (ψ : ℝ → ℝ) ⊆ Ioi 1) :
    ∃ ξ : RealTest, (∀ x, ξ x = ψ x/x) ∧ tsupport (ξ : ℝ → ℝ) ⊆ Ioi 1 := by
  let q (x : ℝ) := ψ x/x
  have hSupport : tsupport q ⊆ tsupport (ψ : ℝ → ℝ) := by
    apply closure_mono
    intro x hx
    change q x ≠ 0 at hx
    change ψ x ≠ 0
    intro h
    exact hx (by simp [q,h])
  have hDiff : ContDiff ℝ (⊤ : ℕ∞) q := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x=0
    · subst x
      have h₀ : (0:ℝ) ∉ tsupport (ψ : ℝ → ℝ) := fun h => by
        have hi : (1:ℝ)<0 := hψ h
        norm_num at hi
      have hEq : q =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h₀] with y hy
        simp [q,hy]
      exact contDiffAt_const.congr_of_eventuallyEq hEq
    · exact ψ.contDiff.contDiffAt.div contDiff_id.contDiffAt hx
  have hCompact : HasCompactSupport q :=
    ψ.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure hSupport
  let ξ : RealTest := ⟨q,hDiff,hCompact,subset_univ _⟩
  exact ⟨ξ,fun _ => rfl,hSupport.trans hψ⟩

private theorem compact_above_one_interval (t a : ℝ) (ht : 1 < t) :
    IsCompact ({x : AboveOne | t≤x.val ∧ x.val≤a}) := by
  apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
  convert (isCompact_Icc : IsCompact (Icc t a)) using 1
  ext x
  exact ⟨fun ⟨y,hy,he⟩ => he ▸ hy,fun hx => ⟨⟨x,ht.trans_le hx.1⟩,hx,rfl⟩⟩

/-- The conclusions of the original J.11 on canonical coefficients and distributions. -/
abbrev OriginalWeightedDistributionsJ11 {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) : Prop :=
    ∃ d : HuangPolynomialData G H A b, ∃ V : ActualExceptionalRealization G H A b,
      ∃ T : ComplexDistribution,
      let a := huangMultiplierA b
      let E := V.extension
      E.exponent=d.degreeExponent ∧ FixedCuspPositiveRadon E ∧
      (∀ n, 1≤n → ∃ K : Distribution (⊤ : Opens ℝ) ℝ ⊤,
        (∀ φ : RealTest, K φ=E.functional n φ) ∧
        Distribution.dsupport (fun φ : RealTest => K φ) ⊆ Icc 0 a ∧
        (∀ φ : RealTest, ∀ e : ℝ, JetBound (2*E.exponent+2) a φ e →
          |K φ|≤E.normConstant*(n+1:ℝ)^2*e) ∧
        (∀ p : Polynomial ℝ, ∀ φ : RealTest,
          (∀ x ∈ Icc 0 a, (φ : ℝ → ℝ) =ᶠ[𝓝 x] (fun y => p.eval y)) →
          K φ = huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p))) ∧
        ∀ (U : Distribution (⊤ : Opens ℝ) ℝ ⊤) (m : ℕ) (C : ℝ),
          (∀ φ : RealTest, ∀ e : ℝ, JetBound m a φ e → |U φ|≤C*e) →
          (∀ p : Polynomial ℝ, ∀ φ : RealTest,
            (∀ x ∈ Icc 0 a, (φ : ℝ → ℝ) =ᶠ[𝓝 x] (fun y => p.eval y)) →
            U φ = huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p))) →
          U=K) ∧
      (∀ φ : RealTest, T φ = ((E.functional 3 φ-2*E.functional 2 φ+E.functional 1 φ : ℝ) : ℂ)) ∧
      Distribution.dsupport (fun φ : RealTest => T φ) ⊆ Icc 0 a ∧
      (∀ φ : RealTest, ∀ e : ℝ, JetBound (2*E.exponent+2) a φ e → ‖T φ‖≤38*E.normConstant*e) ∧
      (∀ p : Polynomial ℝ, ∀ φ : RealTest,
        (∀ x ∈ Icc 0 a, (φ : ℝ → ℝ) =ᶠ[𝓝 x] (fun y => p.eval y)) →
        T φ=(correctionW2 G H A (huangPolynomialTest b (Polynomial.X*p)) : ℂ)) ∧
      (∀ ψ : RealTest, tsupport (ψ : ℝ → ℝ) ⊆ Ioi 1 →
        ∃ ξ : RealTest, (∀ x, ξ x=ψ x/x) ∧
          Integrable (fun x : AboveOne => ψ x.val) V.eta ∧
          T ξ=((∫ x : AboveOne, ψ x.val ∂V.eta : ℝ) : ℂ)) ∧
      ∀ t : ℝ, 1<t → t≤a → V.eta {x | t≤x.val ∧ x.val≤a}<⊤ ∧
        ∃ C : ℝ, 0≤C ∧ V.eta.real {x | t≤x.val ∧ x.val≤a}≤C

set_option maxHeartbeats 0 in
-- The J.11 assembly compares the same distribution and Radon mass on each smooth test.
/-- Original J.11 with the actual fixed-n weighted distributions, their
unweighted positive restrictions, and all polynomial germs of T₂. -/
theorem original_weighted_distributions_J11_of_realization {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (V : ActualExceptionalRealization G H A b) (hOrder : V.extension.exponent = d.degreeExponent)
    (hFixed : FixedCuspPositiveRadon V.extension) :
    OriginalWeightedDistributionsJ11 G H A b := by
  obtain ⟨T,hT,hs,_,hBound,hη,_,_⟩ :=
    actual_critical_weighted_distribution_of_realization G H A B W D b V
  let E := V.extension
  refine ⟨d,V,T,hOrder,hFixed,
    fun n hn => original_fixed_cusp_weighted_distribution G H A B W D b E n hn,
    hT,hs,hBound,?_,?_,?_⟩
  · intro p φ hp
    have h (n : ℕ) (hn : 1≤n) :
        E.functional n φ =
          huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p)) := by
      rw [ActualResolvent.actual_extension_eq_of_germ E n hn φ _ φ.contDiff
        (p.contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞)) hp]
      exact E.polynomial n hn p
    rw [hT,h 3 (by decide),h 2 (by decide),h 1 le_rfl]
    rfl
  · intro ψ hψ
    obtain ⟨ξ,hξ,hSupport⟩ := normalized_test_div ψ hψ
    have h (x : AboveOne) : x.val*ξ x.val=ψ x.val := by
      rw [hξ,mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans x.property))]
    obtain ⟨hI,hMeasure⟩ := hη ξ hSupport
    refine ⟨ξ,hξ,?_,?_⟩
    · simpa only [h] using hI
    · simpa only [h] using hMeasure
  · intro t ht hta
    let := V.locallyFinite
    refine ⟨(compact_above_one_interval t (huangMultiplierA b) ht).measure_lt_top,?_⟩
    let a := huangMultiplierA b
    obtain ⟨χ,hχ,hχ01,hOne,_hZero⟩ := ActualPrefix.interval_smooth_test ((1+t)/2) t a
      (by linarith) (by linarith) hta
    let ψ : RealTest := ⟨χ,hχ.1,hχ.2.1,subset_univ _⟩
    obtain ⟨ξ,hξ,hξSupport⟩ := normalized_test_div ψ hχ.2.2
    have hCancel (x : AboveOne) : x.val*ξ x.val=χ x.val := by
      rw [hξ]
      exact mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans x.property))
    obtain ⟨hI,hValue⟩ := hη ξ hξSupport
    simp only [hCancel] at hI hValue
    have hNonneg : 0 ≤ ∫ x : AboveOne, χ x.val ∂V.eta := integral_nonneg (fun x => (hχ01 x).1)
    have hMass := hI.measure_le_integral (Eventually.of_forall (fun x : AboveOne => (hχ01 x).1))
      (fun (x : AboveOne) (hx : t≤x.val ∧ x.val≤a) => (hOne x hx).ge)
    let J := compactDerivativeNorm a (2*E.exponent+2) ξ
    have hJ := SmoothCertificate.norm_jetBound a (zero_le_one.trans (bump_multiplier_gt_one b).le)
      (2*E.exponent+2) ξ ξ.contDiff
    refine ⟨38*E.normConstant*J,mul_nonneg (mul_nonneg (by norm_num) E.normConstant_nonneg) hJ.1,?_⟩
    have hCost := hBound ξ J hJ
    rw [hValue,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hNonneg] at hCost
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass).trans
      (by rw [ENNReal.toReal_ofReal hNonneg]; exact hCost)

/-- The original J.11 assembly from the ordinary Huang realization. -/
theorem original_weighted_distributions_J11 {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump)
    (hFixed : ∀ E : ActualWeightedExtension G H A b, FixedCuspPositiveRadon E) :
    OriginalWeightedDistributionsJ11 G H A b := by
  obtain ⟨d,V,hOrder⟩ := ActualMeanCorrection.exists_actual_huang_common_order (b:=b) B W D
  exact original_weighted_distributions_J11_of_realization G H A B W D b d V hOrder
    (hFixed V.extension)

end WP.V5.Spectral.ActualDistribution
