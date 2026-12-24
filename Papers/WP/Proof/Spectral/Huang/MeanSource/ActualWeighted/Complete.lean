import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualWeighted.PolynomialFamily
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualExceptionalData

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.ActualSourceWeighted
open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof Set Polynomial WP.V5.Task2.CriticalMoving

/-- The dyadic extension evaluated on the canonical coefficient of the same
actual WP orbitals. The norm bounds and linearity are used in the proof of
convergence. -/
def actualWeightedFunctional {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun k : ℕ =>
    huangCanonicalCoefficients G H A 1 n
      (huangPolynomialTest b (Polynomial.X * shiftedChebyshevTruncation (huangMultiplierA b) f (2 ^ k)))

/-- Actual-source finite-order weighted supplier. The polynomial family,
degree bound, dyadic C-infinity extension and all jet estimates are produced
inside the proof. No desired extension or mean/count estimate is a premise.
The TYPE uses only independent actual coefficients and existing normal B/W/D.
The two old pending weak G/H/A suppliers are not used. -/
theorem actual_source_weighted_extension_with_functional {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump) :
    ∃ E : CriticalMeanSource.ActualWeightedExtension G H A b,
      E.functional = actualWeightedFunctional G H A b := by
  obtain ⟨E,_hE,M,hM,F,hpoly,hbound⟩ := actual_polynomial_family G H A B W D b
  let a := huangMultiplierA b
  have ha : 0<a := by dsimp [a];linarith [bump_multiplier_gt_one b]
  obtain ⟨N,hN,hp,hc⟩ := WeightedExtension.finite_order_extension a ha E M hM F hbound
  refine ⟨{
    exponent := E+1
    exponent_pos := by omega
    normConstant := N
    normConstant_nonneg := hN
    functional := fun n f => WeightedExtension.extension a (F n) f
    polynomial := fun n hn p => (hp n hn p).trans (hpoly n p)
    continuity := hc
  }, ?_⟩
  funext n f
  unfold WeightedExtension.extension WeightedExtension.sequence actualWeightedFunctional
  simp only [hpoly, a]

theorem actual_source_weighted_extension {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump) :
    Nonempty (CriticalMeanSource.ActualWeightedExtension G H A b) := by
  obtain ⟨E, _⟩ := actual_source_weighted_extension_with_functional G H A B W D b
  exact ⟨E⟩

end WP.V5.Spectral.ActualSourceWeighted
