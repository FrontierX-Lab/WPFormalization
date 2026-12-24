import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.Targets
import Papers.WP.Proof.Spectral.Huang.Mean.SmoothPolynomialCertificate.Errors

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualRadon
open WP.External CriticalCountProof CriticalMeanSource SmoothCertificate
open Filter Set Polynomial WP.V5.Task2.CriticalMoving
open scoped _root_.Topology

/-- Every characterized finite-order actual extension is recovered on a smooth
test by the SAME literal polynomial approximants. There is no spectral, mean,
positivity or Radon-existence hypothesis. -/
theorem actual_extension_polynomial_tendsto {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {b : HuangBump}
    (E : ActualWeightedExtension G H A b) (n : ℕ) (hn : 1≤n)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Tendsto (fun Q : ℕ=>E.functional n
      (fun x=>(shiftedChebyshevTruncation (huangMultiplierA b) φ Q).eval x))
        atTop (𝓝 (E.functional n φ)) := by
  let a := huangMultiplierA b
  let m := 2*E.exponent+2
  have ha : 0<a := by dsimp [a];linarith [bump_multiplier_gt_one b]
  have hp (Q : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x=>(shiftedChebyshevTruncation a φ Q).eval x) := by
    convert (difference_smooth a φ hφ Q).add hφ using 1
    funext x
    ring
  have hb (Q : ℕ) :
      |E.functional n (fun x=>(shiftedChebyshevTruncation a φ Q).eval x)-E.functional n φ|≤
        (E.normConstant*(n+1:ℝ)^2)*error a φ m Q := by
    exact E.continuity n hn _ φ (error a φ m Q) (hp Q) hφ
      (error_jets a ha.le φ hφ m Q)
  have ht : Tendsto (fun Q : ℕ=>(E.normConstant*(n+1:ℝ)^2)*error a φ m Q)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (error_tendsto a ha φ hφ m).const_mul (E.normConstant*(n+1:ℝ)^2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun Q=>norm_nonneg _)
    (fun Q=>by simpa only [Real.norm_eq_abs] using hb Q) ht

/-- Polynomial data plus a finite closed-interval jet bound determine every
smooth value, regardless of the chosen finite order and norm constant.
No equality on arbitrary nonsmooth inputs or harmless n=0 data is asserted. -/
theorem actual_extensions_agree_smooth {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {b : HuangBump}
    (E F : ActualWeightedExtension G H A b) (n : ℕ) (hn : 1≤n)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    E.functional n φ=F.functional n φ := by
  have he := actual_extension_polynomial_tendsto E n hn φ hφ
  have hf := actual_extension_polynomial_tendsto F n hn φ hφ
  have hp (Q : ℕ) :
      E.functional n (fun x=>(shiftedChebyshevTruncation (huangMultiplierA b) φ Q).eval x)=
        F.functional n (fun x=>(shiftedChebyshevTruncation (huangMultiplierA b) φ Q).eval x) := by
    rw [E.polynomial n hn,F.polynomial n hn]
  simp_rw [hp] at he
  exact tendsto_nhds_unique he hf

end WP.V5.Spectral.ActualRadon
