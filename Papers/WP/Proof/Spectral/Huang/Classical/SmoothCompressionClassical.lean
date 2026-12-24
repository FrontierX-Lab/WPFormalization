import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.PolynomialTraceMeasurability
import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.Measurability
import Mathlib.Topology.ContinuousMap.Weierstrass
import Papers.WP.Proof.Spectral.Huang.AmbientSource.SmoothExceptionalDiagonal
import Papers.WP.Proof.Spectral.Huang.AmbientSource.SmoothCompressionNorm
import Papers.WP.Proof.Spectral.Huang.Mean.MultiplierWindow.Window
import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.LegacyRetainedMassAdapter
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalSpectralObjects

/-! Ordinary independent pointwise spectral facts only.
Primary Huang arXiv:2611.01477v1 §1.2; Theorem5.3 pp42--44, especially
5.27--5.30 and the fixed-Y bounded-Borel extension after5.37; Lemma6.5
pp50--51, full Fourier/Bessel proof6.21--6.24; and measurability argument
in Theorem6.11 p56 immediately before6.64. These passages were read in full.
There is NO expectation, orbital coefficient, growing-cusp inequality or
mean/point-process limit in any theorem in this module.
-/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External WP.V5.Local.WPSource Set MeasureTheory Real Polynomial Filter
open scoped _root_.Topology

/-- Compact exceptional tests are supported away from the spectral edge.
This is only the ordinary multiplier continuity/range consequence of §1.2. -/
theorem multiplier_test_window (b : HuangBump) (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    ∃ ε F : ℝ, 0<ε ∧ ε<1/4 ∧ 0≤F ∧
      (∀ x : ℝ, |x*ξ x| ≤ F) ∧
      ∀ ell : ℝ, 0<ell → ell<1/4 →
        exceptionalMultiplier b ell ∈ Icc 0 (huangMultiplierA b) ∧
        (1/4-ε<ell → exceptionalMultiplier b ell*ξ (exceptionalMultiplier b ell)=0) := by
  exact MultiplierWindow.multiplier_test_window_proved b ξ hξ

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)

/-- Ordinary family measurability of the actual discrete smooth functional
and the actual compressed smooth trace, as limits of kernel compressions.
Arbitrary choices of an eigenbasis do not affect either finite spectral sum. -/
theorem smooth_trace_measurable (b : HuangBump) (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ)
    (g n : ℕ) (hg : 3≤g) (hn : 1≤n) (L : ℝ) (hL : 1≤L) (Q : ℕ) (hQ : 1≤Q) :
    Measurable (fun X : G.Moduli g n (fun _=>0) =>
      exceptionalStatistic S b X (fun x=>x*ξ x)) ∧
    Measurable (fun X : G.Moduli g n (fun _=>0) =>
      smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b L Q (fun x=>x*ξ x)) := by
  refine ⟨WP.V5.Spectral.PhysicalEnergy.actual_exceptional_statistic_measurable S b g n _
    (measurable_id.mul hξ.1.continuous.measurable), ?_⟩
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hY := DetectorProof.truncationHeight_ge_one L Q hL₀
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by
    dsimp only [ε]
    positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp using fun j => exists_polynomial_near_of_continuousOn 0 (huangMultiplierA b)
    ξ hξ.1.continuous.continuousOn (ε j) (hε j)
  let F (j : ℕ) (X : G.Moduli g n (fun _ => 0)) :=
    DetectorProof.actualRemovedTrace A B W g n hs X b Q (p j) L
  apply measurable_of_tendsto_metrizable (f := F)
    (fun j => WP.V5.AmbientSpectral.measurable_actual_polynomial_removed_trace
      A B W g n hs b L hL₀ Q (p j))
  rw [tendsto_pi_nhds]
  intro X
  obtain ⟨_, basis, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (A.ambient.model g n X).surface.area)
  have hDiag := actual_huang_smooth_removed_diagonal A B W S R g n hs X hn
    b ξ hξ L Q hY basis
  have hNorm := (WP.V5.AmbientSpectral.actual_huang_smooth_compression_norm A.ambient B W
    g n hs X hn b ξ hξ.1.continuous L hL₀ Q _ basis hDiag).2
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hBound := (hε₀.mul_const (DetectorProof.actualTrace A B W g n hs X b Q 1 L))
  rw [zero_mul] at hBound
  apply squeeze_zero (fun _ => dist_nonneg) _ hBound
  intro j
  rw [dist_comm, Real.dist_eq]
  simpa only [F, WP.V5.AmbientSpectral.actualTrace_legacy,
    WP.V5.AmbientSpectral.actualRemovedTrace_legacy] using
      hNorm (p j) (ε j) (hε j).le (fun x hx => (hp j x hx).le)

/-- The independent positive spectral compression estimate, at one fixed
actual cutoff. It connects the literal kernel trace with the actual retained
finite eigenspace sum; no trace or count value is a structure field. -/
theorem smooth_compression_domination (b : HuangBump) (d : HuangPolynomialData G H A b)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) (g n Q : ℕ)
    (hg : 3≤g) (hn : 1≤n) (hQ : 1≤Q) (X : G.Moduli g n (fun _=>0)) :
    0 ≤ DetectorProof.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length ∧
      ∀ (p : Polynomial ℝ) (δ : ℝ), 0≤δ →
        (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x-ξ x|≤δ) →
        |smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
            (fun x=>x*ξ x)-
          DetectorProof.actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length| ≤
          δ*DetectorProof.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length := by
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  have hL : 0 ≤ d.length := zero_le_one.trans d.length_ge_one
  let hY := DetectorProof.truncationHeight_ge_one d.length Q hL
  obtain ⟨_, basis, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (A.ambient.model g n X).surface.area)
  have hDiag := actual_huang_smooth_removed_diagonal A B W S R g n hs X hn
    b ξ hξ d.length Q hY basis
  simpa only [WP.V5.AmbientSpectral.actualTrace_legacy,
    WP.V5.AmbientSpectral.actualRemovedTrace_legacy] using
    WP.V5.AmbientSpectral.actual_huang_smooth_compression_norm A.ambient B W g n hs X hn
      b ξ hξ.1.continuous d.length hL Q _ basis hDiag

/-- Only normalized eigenfunction mass on the SAME actual truncation.
Residual zero Fourier modes are included in Lemma6.5's Bessel estimate. -/
theorem eigen_retained_mass (g n Q : ℕ) (hg : 3≤g) (hn : 1≤n) (hQ : 1≤Q)
    (X : G.Moduli g n (fun _=>0)) (L ε ell : ℝ) (hL : 1≤L)
    (hε : 0<ε) (hεq : ε<1/4) (j : ℕ)
    (hj : S.positiveEigenvalue X j=some ell) (hell : ell≤1/4-ε) :
    0≤retainedMass A B W S R g n (by unfold WP.Stable;omega) X L Q j ∧
      retainedMass A B W S R g n (by unfold WP.Stable;omega) X L Q j≤1 ∧
      1-retainedMass A B W S R g n (by unfold WP.Stable;omega) X L Q j≤
        exp (-(2*sqrt ε*L)*(Q:ℝ)) := by
  exact WP.V5.Spectral.RetainedMassSource.eigen_retained_mass_proved G H A B W S R
    g n Q hg hn hQ X L ε ell hL hε hεq j hj hell

end WP.V5.Spectral.CriticalMeanProof
