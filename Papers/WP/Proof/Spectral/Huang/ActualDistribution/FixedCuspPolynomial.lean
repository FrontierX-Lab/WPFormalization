import Papers.WP.Proof.Spectral.Huang.ActualDistribution.OriginalWeightedDistribution

/-! The fixed-cusp coefficient determines the compact weighted distribution
at the original closed multiplier support. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Polynomial Set TopologicalSpace
open scoped Topology Distributions
universe u v w

namespace WP.V5.Spectral.ActualDistribution

open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof SmoothCertificate
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving

private abbrev RealDistribution := Distribution (⊤ : Opens ℝ) ℝ ⊤

set_option maxHeartbeats 0 in
-- The two distribution bounds are compared via an explicit cutoff and polynomial limit.
/-- A closed-interval jet bound and the polynomial germ values uniquely
determine a real distribution, even if the candidate finite orders differ. -/
private theorem fixedCusp_unique_from_poly {a : ℝ} (ha : 0 < a)
    (T₁ T₂ : RealDistribution) (m₁ m₂ : ℕ) (C₁ C₂ : ℝ)
    (h₁ : ∀ φ : RealTest, ∀ e : ℝ, JetBound m₁ a φ e → |T₁ φ|≤C₁*e)
    (h₂ : ∀ φ : RealTest, ∀ e : ℝ, JetBound m₂ a φ e → |T₂ φ|≤C₂*e)
    (hPoly : ∀ p : Polynomial ℝ, ∀ φ : RealTest,
      (∀ x ∈ Icc 0 a, (φ : ℝ → ℝ) =ᶠ[𝓝 x] (fun y => p.eval y)) → T₁ φ=T₂ φ) :
    T₁=T₂ := by
  ext φ
  obtain ⟨χ,hχ⟩ := ActualResolvent.exists_interval_test_cutoff a ha.le
  let p (Q : ℕ) := shiftedChebyshevTruncation a φ Q
  let q (Q : ℕ) : RealTest :=
    ⟨fun x => χ x*(p Q).eval x,
      χ.contDiff.mul ((p Q).contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞)), χ.hasCompactSupport.mul_right,
      subset_univ _⟩
  have hGerm (Q : ℕ) (x : ℝ) (hx : x∈Icc 0 a) :
      (q Q : ℝ → ℝ) =ᶠ[𝓝 x] (fun y => (p Q).eval y) := by
    filter_upwards [hχ x hx] with y hy
    change χ y*(p Q).eval y=_
    rw [hy,one_mul]
  have hJet (m Q : ℕ) : JetBound m a (q Q-φ : RealTest) (error a φ m Q) := by
    obtain ⟨h0,h⟩ := error_jets a ha.le φ φ.contDiff m Q
    refine ⟨h0,?_⟩
    intro j hj x hx
    have hG : ((q Q-φ : RealTest) : ℝ → ℝ) =ᶠ[𝓝 x] (fun y => (p Q).eval y-φ y) :=
      (hGerm Q x hx).sub Filter.EventuallyEq.rfl
    rw [hG.iteratedDeriv_eq]
    exact h j hj x hx
  have hT (T : RealDistribution) (m : ℕ) (C : ℝ)
      (hT : ∀ φ : RealTest, ∀ e : ℝ, JetBound m a φ e → |T φ|≤C*e) :
      Tendsto (fun Q => T (q Q)) atTop (𝓝 (T φ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := (error_tendsto a ha φ φ.contDiff m).const_mul C
    rw [mul_zero] at h
    apply squeeze_zero (fun _ => norm_nonneg _) _ h
    intro Q
    rw [Real.norm_eq_abs,←map_sub]
    exact hT (q Q-φ) _ (hJet m Q)
  have hSame (Q : ℕ) : T₁ (q Q)=T₂ (q Q) := hPoly (p Q) (q Q) (hGerm Q)
  exact tendsto_nhds_unique ((hT T₁ m₁ C₁ h₁).congr hSame) (hT T₂ m₂ C₂ h₂)

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
  (E : ActualWeightedExtension G H A b)

set_option maxHeartbeats 0 in
-- The existing fixed-cusp distribution is rewritten to its exact polynomial germs.
include B W D in
/-- The fixed-cusp distribution of J.11 with its actual support and norm
bound. Its polynomial data uniquely fix the extension on smooth tests. -/
theorem original_fixed_cusp_weighted_distribution (n : ℕ) (hn : 1 ≤ n) :
    ∃ T : RealDistribution,
      (∀ φ : RealTest, T φ=E.functional n φ) ∧
      Distribution.dsupport (fun φ : RealTest => T φ) ⊆ Icc 0 (huangMultiplierA b) ∧
      (∀ φ : RealTest, ∀ e : ℝ, JetBound (2*E.exponent+2) (huangMultiplierA b) φ e →
        |T φ|≤E.normConstant*(n+1:ℝ)^2*e) ∧
      (∀ p : Polynomial ℝ, ∀ φ : RealTest,
        (∀ x ∈ Icc 0 (huangMultiplierA b), (φ : ℝ → ℝ) =ᶠ[𝓝 x] (fun y => p.eval y)) →
        T φ = huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p))) ∧
      ∀ (U : RealDistribution) (m : ℕ) (C : ℝ),
        (∀ φ : RealTest, ∀ e : ℝ, JetBound m (huangMultiplierA b) φ e → |U φ|≤C*e) →
        (∀ p : Polynomial ℝ, ∀ φ : RealTest,
          (∀ x ∈ Icc 0 (huangMultiplierA b), (φ : ℝ → ℝ) =ᶠ[𝓝 x] (fun y => p.eval y)) →
          U φ = huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p))) →
        U=T := by
  obtain ⟨T,hT,hSupport⟩ := actual_fixed_n_compact_distribution_exists G H A B W D b E n hn
  have hBound (φ : RealTest) (e : ℝ) (h : JetBound (2*E.exponent+2) (huangMultiplierA b) φ e) :
      |T φ|≤E.normConstant*(n+1:ℝ)^2*e := by
    rw [hT]
    exact ActualResponse.actual_extension_jet_bound G H A B W D b E n hn φ φ.contDiff e h
  have hPoly (p : Polynomial ℝ) (φ : RealTest)
      (h : ∀ x ∈ Icc 0 (huangMultiplierA b), (φ : ℝ → ℝ) =ᶠ[𝓝 x] (fun y => p.eval y)) :
      T φ = huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p)) := by
    rw [hT,ActualResolvent.actual_extension_eq_of_germ E n hn φ _ φ.contDiff
      (p.contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞)) h]
    exact E.polynomial n hn p
  refine ⟨T,hT,hSupport,hBound,hPoly,?_⟩
  intro U m C hU hUP
  have ha : 0<huangMultiplierA b := zero_lt_one.trans (bump_multiplier_gt_one b)
  exact fixedCusp_unique_from_poly ha U T m (2*E.exponent+2) C _ hU hBound
    (fun p φ h => (hUP p φ h).trans (hPoly p φ h).symm)

end WP.V5.Spectral.ActualDistribution
