import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.ExtensionLaws

/-! The actual smooth extension's linearity is DERIVED from its independent
polynomial values and finite jet continuity, never added as a result field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualDistribution
open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof Polynomial MeasureTheory
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving Filter
open scoped _root_.Topology

lemma coefficient_const_mul (a c : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    shiftedChebyshevCoefficient a (fun x => c*f x) j = c*shiftedChebyshevCoefficient a f j := by
  unfold shiftedChebyshevCoefficient
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

lemma truncation_const_mul (a c : ℝ) (f : ℝ → ℝ) (Q : ℕ) :
    shiftedChebyshevTruncation a (fun x => c*f x) Q = c • shiftedChebyshevTruncation a f Q := by
  simp only [shiftedChebyshevTruncation, coefficient_const_mul, map_mul,
    Polynomial.smul_eq_C_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  ring

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
  (E : ActualWeightedExtension G H A b)
include G H A B W D

theorem actual_extension_const_mul (n : ℕ) (hn : 1 ≤ n) (c : ℝ)
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) :
    E.functional n (fun x => c*phi x) = c*E.functional n phi := by
  obtain ⟨C, _hC, hExp⟩ := Classical.actual_source_orbital_expansion G H A B W D
  obtain ⟨F, hF⟩ := ActualSourceWeighted.polynomial_linear_family_of_expansion G H A
    (huangCanonicalCoefficients G H A) C hExp b
  have hp (p : Polynomial ℝ) : E.functional n (fun x => (c • p).eval x) =
      c*E.functional n (fun x => p.eval x) := by
    rw [E.polynomial n hn, E.polynomial n hn, ← hF n (c • p), ← hF n p]
    exact map_smul (F n) c p
  have ht := ActualRadon.actual_extension_polynomial_tendsto E n hn phi hphi
  have hc := ActualRadon.actual_extension_polynomial_tendsto E n hn (fun x => c*phi x)
    (contDiff_const.mul hphi)
  have he (Q : ℕ) : E.functional n (fun x =>
      (shiftedChebyshevTruncation (huangMultiplierA b) (fun y => c*phi y) Q).eval x) =
      c*E.functional n (fun x => (shiftedChebyshevTruncation (huangMultiplierA b) phi Q).eval x) := by
    rw [truncation_const_mul]
    exact hp _
  simp_rw [he] at hc
  exact tendsto_nhds_unique hc (ht.const_mul c)

theorem actual_extension_add (n : ℕ) (hn : 1 ≤ n) (phi chi : ℝ → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) :
    E.functional n (fun x => phi x+chi x) = E.functional n phi+E.functional n chi := by
  have hneg : E.functional n (fun x => -chi x) = -E.functional n chi := by
    simpa only [neg_one_mul] using actual_extension_const_mul G H A B W D b E n hn (-1) chi hchi
  have h := ActualResponse.actual_extension_sub G H A B W D b E n hn phi (fun x => -chi x) hphi hchi.neg
  simpa only [sub_neg_eq_add, hneg] using h

end WP.V5.Spectral.ActualDistribution
