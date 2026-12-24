import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.Uniqueness
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualWeighted.PolynomialFamily
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.DyadicLimits

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualResponse
open WP.External CriticalCountProof CriticalMeanSource Polynomial Filter
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving
open scoped _root_.Topology

private theorem actual_polynomial_linear_exists {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:ClassicalBorderedWPSource W A.bordered) (b:HuangBump) :
    ∃ F:ℕ→Polynomial ℝ→ₗ[ℝ] ℝ,∀ n:ℕ,∀ p:Polynomial ℝ,
      F n p=huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p)) := by
  obtain ⟨C,_hC,hExp⟩ := Classical.actual_source_orbital_expansion G H A B W D
  exact ActualSourceWeighted.polynomial_linear_family_of_expansion G H A
    (huangCanonicalCoefficients G H A) C hExp b

/-- Smooth linearity is derived from the actual polynomial dictionary and
finite-order uniqueness. It is not added as a structure/result field. -/
theorem actual_extension_sub {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:ClassicalBorderedWPSource W A.bordered) (b:HuangBump)
    (E:ActualWeightedExtension G H A b) (n:ℕ) (hn:1≤n)
    (φ χ:ℝ→ℝ) (hφ:ContDiff ℝ (⊤:ℕ∞) φ) (hχ:ContDiff ℝ (⊤:ℕ∞) χ) :
    E.functional n (fun x=>φ x-χ x)=E.functional n φ-E.functional n χ := by
  obtain ⟨F,hF⟩ := actual_polynomial_linear_exists G H A B W D b
  have hp (p q:Polynomial ℝ) :
      E.functional n (fun x=>(p-q).eval x)=
        E.functional n (fun x=>p.eval x)-E.functional n (fun x=>q.eval x) := by
    rw [E.polynomial n hn,E.polynomial n hn,E.polynomial n hn,
      ←hF n (p-q),←hF n p,←hF n q]
    exact map_sub (F n) p q
  have hφt := ActualRadon.actual_extension_polynomial_tendsto E n hn φ hφ
  have hχt := ActualRadon.actual_extension_polynomial_tendsto E n hn χ hχ
  have hsub := ActualRadon.actual_extension_polynomial_tendsto E n hn (fun x=>φ x-χ x) (hφ.sub hχ)
  have he (Q:ℕ) :
      E.functional n (fun x=>(shiftedChebyshevTruncation (huangMultiplierA b) (fun y=>φ y-χ y) Q).eval x)=
      E.functional n (fun x=>(shiftedChebyshevTruncation (huangMultiplierA b) φ Q).eval x)-
      E.functional n (fun x=>(shiftedChebyshevTruncation (huangMultiplierA b) χ Q).eval x) := by
    rw [WeightedExtension.truncation_sub _ φ χ hφ.continuous hχ.continuous]
    exact hp _ _
  simp_rw [he] at hsub
  exact tendsto_nhds_unique hsub (hφt.sub hχt)

theorem actual_extension_zero {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:ClassicalBorderedWPSource W A.bordered) (b:HuangBump)
    (E:ActualWeightedExtension G H A b) (n:ℕ) (hn:1≤n) :
    E.functional n (fun _=>0)=0 := by
  obtain ⟨F,hF⟩ := actual_polynomial_linear_exists G H A B W D b
  have h := E.polynomial n hn (0:Polynomial ℝ)
  rw [←hF n 0] at h
  simpa only [Polynomial.eval_zero,map_zero] using h

theorem actual_extension_jet_bound {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:ClassicalBorderedWPSource W A.bordered) (b:HuangBump)
    (E:ActualWeightedExtension G H A b) (n:ℕ) (hn:1≤n)
    (φ:ℝ→ℝ) (hφ:ContDiff ℝ (⊤:ℕ∞) φ) (Z:ℝ)
    (hj:CriticalMeanProof.JetBound (2*E.exponent+2) (huangMultiplierA b) φ Z) :
    |E.functional n φ|≤E.normConstant*(n+1:ℝ)^2*Z := by
  have hz := actual_extension_zero G H A B W D b E n hn
  have h := E.continuity n hn φ (fun _=>0) Z hφ contDiff_const (by simpa only [sub_zero] using hj)
  simpa only [hz,sub_zero] using h

end WP.V5.Spectral.ActualResponse
