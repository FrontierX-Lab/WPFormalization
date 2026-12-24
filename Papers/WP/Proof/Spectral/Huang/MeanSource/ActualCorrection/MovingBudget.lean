import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.SmoothQuadratic
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Realization
import Papers.WP.Proof.Spectral.Huang.Mean.ExpectedTraceBridges

/-! The finite moving-test correction budget in (K.3), on the actual
Huang coefficients. Both low-degree cusp terms are controlled uniformly in
varying tests, and the leading term uses the exact weighted eta pairing. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Real Filter Polynomial MeasureTheory Set
open scoped _root_.Topology

variable {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)

include B W D

/-- Exact extension of the binomial cusp polynomial to any individual smooth
test. The same identity can be used on each changing test of the moving
regime, without a fixed-test limit assumption. -/
theorem actual_smooth_correction_binomial (V : ActualExceptionalRealization G H A b)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) (n : ℕ) (hn : 1 ≤ n) :
    let E := V.extension
    E.functional n ξ =
      (3*E.functional 1 ξ-3*E.functional 2 ξ+E.functional 3 ξ) +
      (n:ℝ)*(3*E.functional 2 ξ-2*E.functional 1 ξ-E.functional 3 ξ) +
      (Nat.choose n 2:ℝ)*(∫ x : AboveOne,x.val*ξ x.val ∂V.eta) := by
  dsimp only
  rw [← (V.weighted ξ hξ).2]
  exact actual_cusp_quadratic_smooth G H A B W D b V.extension ξ hξ.1 n hn

/-- Uniform weighted coefficient budget for a genuine changing smooth test.
The only test inputs are its finite jet norm and the polynomial jet error. -/
theorem moving_correction_eta_budget (V : ActualExceptionalRealization G H A b) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (_hn : 1 ≤ n) (ξ : ℝ → ℝ) (_hξ : ExceptionalTest ξ)
      (p : Polynomial ℝ) (Bξ e : ℝ) (_hBξ : 1 ≤ Bξ) (_he : 0 ≤ e),
      JetBound (2*V.extension.exponent+2) (huangMultiplierA b) ξ Bξ →
      JetBound (2*V.extension.exponent+2) (huangMultiplierA b) (fun x => p.eval x-ξ x) e →
      |firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p))-
        (Nat.choose n 2:ℝ)*(∫ x : AboveOne,x.val*ξ x.val ∂V.eta)| ≤
        C*((n+1:ℝ)^2*e+(n+1:ℝ)*Bξ) := by
  let E := V.extension
  let B₀ := |E.functional 1 (fun _ => 0)|+|E.functional 2 (fun _ => 0)|+|E.functional 3 (fun _ => 0)|
  let K := 16*E.normConstant+B₀
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hK : 0 ≤ K := add_nonneg (mul_nonneg (by norm_num) E.normConstant_nonneg) hB₀
  let C := E.normConstant+7*K
  refine ⟨C,add_nonneg E.normConstant_nonneg (mul_nonneg (by norm_num) hK),?_⟩
  intro n hn ξ hξ p Bξ e hBξ he hJet hError
  let η := ∫ x : AboveOne,x.val*ξ x.val ∂V.eta
  have hBξ0 : 0 ≤ Bξ := zero_le_one.trans hBξ
  have hBound (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) (hJ : |E.functional j (fun _ => 0)| ≤ B₀) :
      |E.functional j ξ| ≤ K*Bξ := by
    have h₀ := E.continuity j hj ξ (fun _ => 0) Bξ hξ.1 contDiff_const
      (by simpa only [sub_zero] using hJet)
    have hJr : (j:ℝ) ≤ 3 := by exact_mod_cast hj'
    have hJ0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
    have hSq : (j+1:ℝ)^2 ≤ 16 := by
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ (j+1:ℝ)) (by linarith : (j+1:ℝ) ≤ 4) 2
      norm_num at h
      exact h
    have hδ : E.normConstant*(j+1:ℝ)^2*Bξ ≤ (16*E.normConstant)*Bξ := by
      calc
        _ ≤ (E.normConstant*16)*Bξ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSq E.normConstant_nonneg) hBξ0
        _ = _ := by ring
    calc
      _ ≤ |E.functional j ξ-E.functional j (fun _ => 0)| + |E.functional j (fun _ => 0)| := by
        simpa only [sub_add_cancel] using abs_add_le (E.functional j ξ-E.functional j (fun _ => 0))
          (E.functional j (fun _ => 0))
      _ ≤ (16*E.normConstant)*Bξ+B₀*Bξ :=
        add_le_add (h₀.trans hδ) (hJ.trans (le_mul_of_one_le_right hB₀ hBξ))
      _ = _ := by dsimp only [K]; ring
  let b₁ := |E.functional 1 (fun _ => 0)|
  let b₂ := |E.functional 2 (fun _ => 0)|
  let b₃ := |E.functional 3 (fun _ => 0)|
  have hb₁ : 0 ≤ b₁ := abs_nonneg _
  have hb₂ : 0 ≤ b₂ := abs_nonneg _
  have hb₃ : 0 ≤ b₃ := abs_nonneg _
  have hj₁ := hBound 1 (by norm_num) (by norm_num) (show b₁ ≤ b₁+b₂+b₃ by linarith)
  have hj₂ := hBound 2 (by norm_num) (by norm_num) (show b₂ ≤ b₁+b₂+b₃ by linarith)
  have hj₃ := hBound 3 (by norm_num) (by norm_num) (show b₃ ≤ b₁+b₂+b₃ by linarith)
  have hTri (x y : ℝ) : |x-y| ≤ |x|+|y| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le x 0 y
  let u₀ := 3*E.functional 1 ξ-3*E.functional 2 ξ+E.functional 3 ξ
  let u₁ := 3*E.functional 2 ξ-2*E.functional 1 ξ-E.functional 3 ξ
  have hu₀ : |u₀| ≤ 7*(K*Bξ) := by
    dsimp only [u₀]
    calc
      _ ≤ |3*E.functional 1 ξ-3*E.functional 2 ξ|+|E.functional 3 ξ| := abs_add_le _ _
      _ ≤ (|3*E.functional 1 ξ|+|3*E.functional 2 ξ|)+|E.functional 3 ξ| := by exact add_le_add_left (hTri _ _) _
      _ ≤ _ := by rw [abs_mul,abs_mul]; norm_num; linarith only [hj₁,hj₂,hj₃]
  have hu₁ : |u₁| ≤ 6*(K*Bξ) := by
    dsimp only [u₁]
    calc
      _ ≤ |3*E.functional 2 ξ-2*E.functional 1 ξ|+|E.functional 3 ξ| := hTri _ _
      _ ≤ (|3*E.functional 2 ξ|+|2*E.functional 1 ξ|)+|E.functional 3 ξ| := by exact add_le_add_left (hTri _ _) _
      _ ≤ _ := by rw [abs_mul,abs_mul]; norm_num; linarith only [hj₁,hj₂,hj₃]
  have hP := E.continuity n hn (fun x => p.eval x) ξ e
    (by simpa using p.contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞)) hξ.1 hError
  have hQ : E.functional n ξ = u₀+(n:ℝ)*u₁+(Nat.choose n 2:ℝ)*η :=
    actual_smooth_correction_binomial G H A B W D b V ξ hξ n hn
  have hDiff : |E.functional n ξ-(Nat.choose n 2:ℝ)*η| ≤ 7*K*((n+1:ℝ)*Bξ) := by
    rw [hQ,add_sub_cancel_right]
    calc
      _ ≤ |u₀|+|(n:ℝ)*u₁| := abs_add_le _ _
      _ ≤ (7*(K*Bξ))+(n:ℝ)*(6*(K*Bξ)) := by
        rw [show |(n:ℝ)*u₁|=(n:ℝ)*|u₁| by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]]
        exact add_le_add hu₀ (mul_le_mul_of_nonneg_left hu₁ (Nat.cast_nonneg n))
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mul_nonneg hK hBξ0)]
  change |huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p)) - _| ≤ _
  rw [← E.polynomial n hn]
  calc
    _ ≤ |E.functional n (fun x => p.eval x)-E.functional n ξ|+
        |E.functional n ξ-(Nat.choose n 2:ℝ)*η| := abs_sub_le _ _ _
    _ ≤ E.normConstant*((n+1:ℝ)^2*e)+7*K*((n+1:ℝ)*Bξ) := by
      exact add_le_add (hP.trans_eq (by ring)) hDiff
    _ ≤ C*((n+1:ℝ)^2*e+(n+1:ℝ)*Bξ) := by
      dsimp only [C]
      nlinarith [mul_nonneg E.normConstant_nonneg (mul_nonneg (by positivity : 0 ≤ (n+1:ℝ)) hBξ0),
        mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (7:ℝ)) hK) (mul_nonneg (sq_nonneg (n+1:ℝ)) he)]

/-- Actual finite moving-trace budget in (K.3), with the existing exact
Huang orbital remainder. The polynomial and full jet errors are allowed to
depend on the surface type and truncation degree, with one shared constant. -/
theorem expected_moving_trace_eta_budget
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (d : HuangPolynomialData G H A b) (V : ActualExceptionalRealization G H A b)
    (Z : ℝ) (hZ : 0 ≤ Z) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g n Q : ℕ) (_hg : 3 ≤ g) (_hn : 1 ≤ n) (_hQ : 1 ≤ Q),
    IsProbabilityMeasure (wpProbability G g n) → ∀ (ξ : ℝ → ℝ), ExceptionalTest ξ →
    ∀ (p : Polynomial ℝ) (e₀ eₘ Bξ : ℝ), 0 ≤ e₀ → 0 ≤ eₘ → 1 ≤ Bξ →
      (Polynomial.X*p).natDegree ≤ Q → HuangPolynomialBound b p Z →
      (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x-ξ x| ≤ e₀) →
      JetBound (2*V.extension.exponent+2) (huangMultiplierA b) (fun x => p.eval x-ξ x) eₘ →
      JetBound (2*V.extension.exponent+2) (huangMultiplierA b) ξ Bξ →
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n 0
        (huangConvolutionTest b 1) d.length ≤ (g:ℝ) →
      Integrable (fun X => smoothRemovedTrace A B W S R g n (by unfold WP.Stable; omega) X b d.length Q
        (fun x => x*ξ x)) (wpProbability G g n) ∧
      |(∫ X,smoothRemovedTrace A B W S R g n (by unfold WP.Stable; omega) X b d.length Q
          (fun x => x*ξ x) ∂wpProbability G g n) -
        ((Nat.choose n 2:ℝ)/(g:ℝ)) * (∫ x : AboveOne,x.val*ξ x.val ∂V.eta)| ≤
        C * (((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*e₀+huangPolynomialRemainder G H A b g n Q p d.length+
          (n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)+
          ((n+1:ℝ)^2/(g:ℝ))*eₘ+((n+1:ℝ)/(g:ℝ))*Bξ) := by
  obtain ⟨C₁,hC₁,hTrace⟩ := expected_smooth_trace_budget G H A B W S R b d Z hZ
  obtain ⟨C₂,hC₂,hEta⟩ := moving_correction_eta_budget G H A B W D b V
  refine ⟨C₁+C₂,by linarith,?_⟩
  intro g n Q hg hn hQ hProb ξ hξ p e₀ eₘ Bξ he₀ heₘ hBξ hDeg hNorm hSup hJet hB hBase
  have hT := hTrace ξ hξ g n Q hg hn hQ hProb p e₀ he₀ hDeg hNorm hSup hBase
  have hE := hEta n hn ξ hξ p Bξ eₘ hBξ heₘ hB hJet
  refine ⟨hT.1,?_⟩
  let X : ℝ := ∫ Y,smoothRemovedTrace A B W S R g n (by unfold WP.Stable; omega) Y b d.length Q
    (fun x => x*ξ x) ∂wpProbability G g n
  let p₁ := firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p))
  let p₂ := (Nat.choose n 2:ℝ) * (∫ x : AboveOne,x.val*ξ x.val ∂V.eta)
  let U := ((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*e₀+huangPolynomialRemainder G H A b g n Q p d.length+
    (n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)
  let E := ((n+1:ℝ)^2/(g:ℝ))*eₘ+((n+1:ℝ)/(g:ℝ))*Bξ
  have hgR : 0 < (g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have hRatio : |p₁/(g:ℝ)-p₂/(g:ℝ)| ≤ C₂*E := by
    rw [← sub_div,abs_div,abs_of_pos hgR]
    calc
      _ ≤ (C₂*((n+1:ℝ)^2*eₘ+(n+1:ℝ)*Bξ))/(g:ℝ) := div_le_div_of_nonneg_right hE hgR.le
      _ = C₂*E := by dsimp only [E]; ring
  have hS : 0 ≤ U := by
    dsimp only [U,huangPolynomialRemainder]
    have hArea := surfaceArea_pos g n hg
    have hHeight : 0 ≤ truncationHeight d.length Q := by
      have h := truncationHeight_ge_one d.length Q (by linarith [d.length_ge_one])
      linarith
    positivity
  have hE' : 0 ≤ E := by dsimp only [E]; positivity
  change |X-((Nat.choose n 2:ℝ)/(g:ℝ)) * (∫ x : AboveOne,x.val*ξ x.val ∂V.eta)| ≤ _
  rw [show ((Nat.choose n 2:ℝ)/(g:ℝ)) * (∫ x : AboveOne,x.val*ξ x.val ∂V.eta)=p₂/(g:ℝ) by
    dsimp [p₂]; ring]
  calc
    _ ≤ |X-p₁/(g:ℝ)|+|p₁/(g:ℝ)-p₂/(g:ℝ)| := abs_sub_le _ _ _
    _ ≤ C₁*U+C₂*E := add_le_add hT.2 hRatio
    _ ≤ (C₁+C₂)*(U+E) := by nlinarith [mul_nonneg hC₂ hS,mul_nonneg (zero_le_one.trans hC₁) hE']
    _ = _ := by dsimp only [U,E]; ring

end WP.V5.Spectral.ActualMeanCorrection
