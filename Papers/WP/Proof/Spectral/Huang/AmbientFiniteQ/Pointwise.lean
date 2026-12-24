import Papers.WP.Proof.Spectral.Huang.AmbientFiniteQ.Count
import Papers.WP.Proof.Spectral.Huang.PositiveDensityTransfer.FiniteQ

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.AmbientFiniteQ
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.AmbientTransfer CriticalCountProof CriticalMeanProof DetectorProof
open WP.V5.Spectral.AllGenusCusp PositiveDensityTrace PositiveDensityTransfer SharpFirstMoment
open MeasureTheory Polynomial Real Set Filter
variable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
 (H:HyperbolicCurveGeometry.{u,v,w} G)(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:WP.V5.Local.Joint.SourceBundle A hc)(W:ClassicalWPSource B)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
include G H A B W S RH
lemma actual_pointwise_spectral_orbital_all_genus (b : HuangBump) (L testBound:ℝ)(hL:1 ≤ L)(hTestBound:0 ≤ testBound)
    (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
    (xi : ℝ → ℝ) (hxi : ExceptionalTest xi) (eps F I J : ℝ)
    (heps : 0 < eps) (heps4 : eps < 1/4) (hF : 0 ≤ F) (_hI : 0 ≤ I) (_hJ : 0 ≤ J)
    (hbound : ∀ x : ℝ, |x*xi x| ≤ F)
    (hwindow : ∀ ell : ℝ, 0 < ell → ell < 1/4 → 1/4-eps < ell →
      exceptionalMultiplier b ell*xi (exceptionalMultiplier b ell)=0)
    (g n Q : ℕ) (hn : 3 ≤ n) (hQ : 1 ≤ Q)
    (hgn:g≤ n) (p : Polynomial ℝ) (delta : ℝ) (hdelta : 0 ≤ delta)
    (hdeg : (Polynomial.X*p).natDegree ≤ Q)
    (happrox : ∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x-xi x| ≤ delta)
    (hid : |identityTerm b p| ≤ I*delta)
    (hpar : |parabolicTerm b p L Q| ≤ J*(Q : ℝ)^2*delta)
    (X : G.Moduli g n (fun _ => 0)) :
    |exceptionalStatistic S b X (fun x => x*xi x)-
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*L)| ≤
      F*exp (-(2*sqrt eps*L)*(Q : ℝ))*(huangPositiveCount S X (1/4-eps) : ℝ)+
      delta*WP.V5.AmbientSpectral.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 L+
      (((6*Real.pi)*I+J*(Q : ℝ)^2)*(n : ℝ))*delta+F+huangMultiplierA b*delta := by
  have hlo := WP.V5.AmbientTransfer.actual_retained_trace_loss_all_genus A B W S RH g n (by unfold WP.Stable;omega) (by omega) Q hQ X b L eps F
    hL heps hF (fun x => x*xi x) hbound hwindow
  have hcmp := (WP.V5.AmbientSpectral.Classical.smooth_compression G H A B W S RH b L testBound hL hTestBound hTest xi hxi g n Q (by unfold WP.Stable;omega) hn hQ X).2 p delta hdelta happrox
  have heq := WP.V5.AmbientSpectral.Classical.exact_removed_trace G H A B W b L testBound hL hTestBound hTest g n Q (by unfold WP.Stable;omega) hn hQ p hdeg X
  have hY := truncationHeight_ge_one L Q (by linarith [hL])
  have har := removed_area_cusp_scale g n hn hgn (truncationHeight L Q) hY
  have hau : surfaceArea g n-(n:ℝ)/truncationHeight L Q≤6*Real.pi*(n:ℝ):=har.2
  have hi : |(surfaceArea g n-(n : ℝ)/truncationHeight L Q)*identityTerm b p| ≤
      (6*Real.pi)*(n : ℝ)*(I*delta) := by
    rw [abs_mul,abs_of_nonneg har.1]
    exact mul_le_mul hau hid (abs_nonneg _) (by positivity)
  have hp : |(n : ℝ)*parabolicTerm b p L Q| ≤ (n : ℝ)*(J*(Q : ℝ)^2*delta) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hpar (Nat.cast_nonneg n)
  have hc := constant_retained_mass_mem_cusp g n hn (truncationHeight L Q) hY
  have hv := constant_polynomial_value_bound b xi F delta hbound p happrox
  have hconst : |(1-(n : ℝ)/(surfaceArea g n*truncationHeight L Q))*
      (Polynomial.X*p).eval (huangMultiplierA b)| ≤ F+huangMultiplierA b*delta := by
    rw [abs_mul,abs_of_nonneg hc.1]
    exact (mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _)).trans (by simpa only [one_mul] using hv)
  have htri := spectral_orbital_triangle
    (exceptionalStatistic S b X (fun x => x*xi x))
    (WP.V5.AmbientSpectral.smoothRemovedTrace A B W S RH g n (by unfold WP.Stable;omega) X b L Q (fun x => x*xi x))
    (WP.V5.AmbientSpectral.actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p L)
    (huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*L))
    ((surfaceArea g n-(n : ℝ)/truncationHeight L Q)*identityTerm b p)
    ((n : ℝ)*parabolicTerm b p L Q)
    ((1-(n : ℝ)/(surfaceArea g n*truncationHeight L Q))*(Polynomial.X*p).eval (huangMultiplierA b)) heq
  nlinarith


end WP.V5.AmbientFiniteQ
