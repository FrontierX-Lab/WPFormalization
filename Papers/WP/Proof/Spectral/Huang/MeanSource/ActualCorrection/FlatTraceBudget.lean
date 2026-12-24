import Papers.WP.Proof.Spectral.Huang.Mean.SmoothEdgeTrace
import Papers.WP.Proof.Spectral.Huang.Mean.ExpectedTraceBridges
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.SmoothQuadratic
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.ExtensionLaws

/-! The literal changing-test error bound for tests flat at the multiplier
edge, expressed through the weighted distribution before removing weights. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Filter MeasureTheory Polynomial Set
open scoped _root_.Topology

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
  (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)

set_option maxHeartbeats 0 in
-- The literal quadratic coefficient is bounded by the same jet norms at three cusp counts.
include B W D in
private theorem flat_quadratic_coefficient_bound (E : ActualWeightedExtension G H A b)
    (n : ℕ) (hn : 1 ≤ n) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (p : Polynomial ℝ) (Bξ e : ℝ)
    (hJet : JetBound (2 * E.exponent + 2) (huangMultiplierA b) ξ Bξ)
    (hError : JetBound (2 * E.exponent + 2) (huangMultiplierA b) (fun x => p.eval x - ξ x) e) :
    let T₂ := E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ
    |firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p))-(Nat.choose n 2:ℝ)*T₂| ≤
      (112*E.normConstant)*((n+1:ℝ)^2*e+(n+1:ℝ)*Bξ) := by
  dsimp only
  let C := E.normConstant
  let T₂ := E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ
  have hC : 0≤C := E.normConstant_nonneg
  have hBound (j : ℕ) (h₁ : 1≤j) (h₃ : j≤3) : |E.functional j ξ|≤16*(C*Bξ) := by
    have hB := ActualResponse.actual_extension_jet_bound G H A B W D b E j h₁ ξ hξ Bξ hJet
    have hj : (j:ℝ)≤3 := by exact_mod_cast h₃
    have hp : (j+1:ℝ)^2≤16 := by
      calc
        _ ≤ (4:ℝ)^2 := pow_le_pow_left₀ (show 0≤(j+1:ℝ) by positivity)
          (show (j+1:ℝ)≤4 by linarith) 2
        _ = 16 := by norm_num
    exact hB.trans (by
      calc
        _ = (C*Bξ)*(j+1:ℝ)^2 := by rw [mul_right_comm]
        _ ≤ (C*Bξ)*16 := mul_le_mul_of_nonneg_left hp (mul_nonneg hC hJet.1)
        _ = _ := mul_comm _ _)
  let u₀ := 3*E.functional 1 ξ-3*E.functional 2 ξ+E.functional 3 ξ
  let u₁ := 3*E.functional 2 ξ-2*E.functional 1 ξ-E.functional 3 ξ
  have h₁ := abs_le.mp (hBound 1 (by decide) (by decide))
  have h₂ := abs_le.mp (hBound 2 (by decide) (by decide))
  have h₃ := abs_le.mp (hBound 3 (by decide) (by decide))
  have h₀c : |u₀|≤112*(C*Bξ) := by
    apply abs_le.mpr
    dsimp [u₀]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  have h₁c : |u₁|≤96*(C*Bξ) := by
    apply abs_le.mpr
    dsimp [u₁]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  have hPoly := E.continuity n hn (fun x => p.eval x) ξ e
    (p.contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞)) hξ hError
  have hIdentity : E.functional n ξ = u₀+(n:ℝ)*u₁+(Nat.choose n 2:ℝ)*T₂ :=
    actual_cusp_quadratic_smooth G H A B W D b E ξ hξ n hn
  change |huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p)) -
    (Nat.choose n 2:ℝ)*T₂| ≤ _
  rw [←E.polynomial n hn]
  calc
    _ ≤ |E.functional n (fun x => p.eval x)-E.functional n ξ|+
      |E.functional n ξ-(Nat.choose n 2:ℝ)*T₂| := abs_sub_le _ _ _
    _ ≤ C*(n+1:ℝ)^2*e+(|u₀|+(n:ℝ)*|u₁|) := by
      apply add_le_add hPoly
      rw [hIdentity,add_sub_cancel_right]
      simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using abs_add_le u₀ ((n:ℝ)*u₁)
    _ ≤ C*(n+1:ℝ)^2*e+(112*(C*Bξ)+(n:ℝ)*(96*(C*Bξ))) :=
      add_le_add le_rfl (add_le_add h₀c (mul_le_mul_of_nonneg_left h₁c (Nat.cast_nonneg n)))
    _ ≤ (112*C)*((n+1:ℝ)^2*e+(n+1:ℝ)*Bξ) := by
      nlinarith only [mul_nonneg hC (mul_nonneg (sq_nonneg (n+1:ℝ)) hError.1),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mul_nonneg hC hJet.1)]

set_option maxHeartbeats 0 in
-- The expectation estimate combines the exact trace transfer with its polynomial remainder.
include B W D in
/-- The expected flat-test approximation with all five errors of (K.3).
The polynomial orbital error is still given by its literal remainder. -/
theorem expected_flat_trace_distribution_budget
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (d : HuangPolynomialData G H A b) (E : ActualWeightedExtension G H A b)
    (Z : ℝ) (hZ : 0 ≤ Z) :
    ∃ C : ℝ, 1≤C ∧ ∀ (g n Q : ℕ) (hg : 3≤g) (hn : 1≤n) (hQ : 1≤Q),
    IsProbabilityMeasure (wpProbability G g n) →
    ∀ (ξ : ℝ→ℝ), ContDiff ℝ (⊤:ℕ∞) ξ → (∀ x∈Icc 0 (1:ℝ), ξ x=0) →
    ∀ (p : Polynomial ℝ) (e₀ eₘ Bξ : ℝ), 0≤e₀ →
      (Polynomial.X*p).natDegree≤Q → HuangPolynomialBound b p Z →
      (∀ x∈Icc 0 (huangMultiplierA b), |p.eval x-ξ x|≤e₀) →
      JetBound (2*E.exponent+2) (huangMultiplierA b) (fun x=>p.eval x-ξ x) eₘ →
      JetBound (2*E.exponent+2) (huangMultiplierA b) ξ Bξ →
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n 0
        (huangConvolutionTest b 1) d.length ≤ (g:ℝ) →
      let hs : WP.Stable g n := by unfold WP.Stable; omega
      let T₂ := E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ
      Integrable (fun X => smoothRemovedTrace A B W S R g n hs X b d.length Q
        (fun x=>x*ξ x)) (wpProbability G g n) ∧
      |(∫ X,smoothRemovedTrace A B W S R g n hs X b d.length Q
          (fun x=>x*ξ x) ∂wpProbability G g n)-((Nat.choose n 2:ℝ)/(g:ℝ))*T₂| ≤
        C*(((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*e₀+huangPolynomialRemainder G H A b g n Q p d.length+
          (n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)+
          ((n+1:ℝ)^2/(g:ℝ))*eₘ+((n+1:ℝ)/(g:ℝ))*Bξ) := by
  obtain ⟨K,hK,h⟩ := expected_smooth_trace_budget_core G H A B W S R b d Z hZ
  let L := 112*E.normConstant
  have hL : 0≤L := mul_nonneg (by norm_num) E.normConstant_nonneg
  refine ⟨K+L,by linarith,?_⟩
  intro g n Q hg hn hQ hProb ξ hξ hZero p e₀ eₘ Bξ he₀ hdeg hNorm hApprox hError hJet hBase
  dsimp only
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  let X := ∫ Y, smoothRemovedTrace A B W S R g n hs Y b d.length Q
    (fun x => x * ξ x) ∂wpProbability G g n
  let C₁ := firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p))
  let C₂ := (Nat.choose n 2:ℝ)*(E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ)
  let U := ((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*e₀+huangPolynomialRemainder G H A b g n Q p d.length+
    (n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)
  let V := ((n+1:ℝ)^2/(g:ℝ))*eₘ+((n+1:ℝ)/(g:ℝ))*Bξ
  have hComp := smooth_compression_on_interval_flat G H A B W S R b d g n Q hg hn hQ ξ hξ hZero
  obtain ⟨hI,hTrace⟩ := h ξ hZero g n Q hg hn hQ hProb p e₀ he₀ hdeg
    hNorm hApprox hBase hComp.1 (fun X=>hComp.2 X p e₀ he₀ hApprox)
  change |X-C₁/(g:ℝ)|≤K*U at hTrace
  have hCoeff := flat_quadratic_coefficient_bound G H A B W D b E n hn ξ hξ p Bξ eₘ hJet hError
  have hg₀ : 0<(g:ℝ) := Nat.cast_pos.mpr (by omega)
  have hC₃ : |C₁/(g:ℝ)-C₂/(g:ℝ)|≤L*V := by
    rw [←sub_div,abs_div,abs_of_pos hg₀]
    calc
      _ ≤ (L*((n+1:ℝ)^2*eₘ+(n+1:ℝ)*Bξ))/(g:ℝ) :=
        div_le_div_of_nonneg_right hCoeff hg₀.le
      _ = _ := by dsimp only [V]; ring
  have hU : 0≤U := by
    have hA := surfaceArea_pos g n hg
    have hY := truncationHeight_ge_one d.length Q (by linarith [d.length_ge_one])
    dsimp only [U,huangPolynomialRemainder]
    positivity
  have hV : 0≤V := by
    have h₁ := hError.1
    have h₂ := hJet.1
    dsimp only [V]
    positivity
  refine ⟨hI,?_⟩
  change |X-((Nat.choose n 2:ℝ)/(g:ℝ))*(E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ)| ≤ _
  rw [show ((Nat.choose n 2:ℝ)/(g:ℝ))*(E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ)=
    C₂/(g:ℝ) by dsimp only [C₂]; ring]
  calc
    _ ≤ |X-C₁/(g:ℝ)|+|C₁/(g:ℝ)-C₂/(g:ℝ)| := abs_sub_le _ _ _
    _ ≤ K*U+L*V := add_le_add hTrace hC₃
    _ ≤ (K+L)*(U+V) := by nlinarith only [mul_nonneg hL hU,mul_nonneg (zero_le_one.trans hK) hV]
    _ = _ := by dsimp only [U,V,L]; ring

end WP.V5.Spectral.ActualMeanCorrection
