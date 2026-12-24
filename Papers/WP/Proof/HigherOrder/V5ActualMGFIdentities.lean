import Papers.WP.Proof.Volumes.MarkedGeneratingPositivity
import Papers.WP.Proof.Analysis.RatioSaddleRegularity
import Papers.WP.Proof.Volumes.TransportProof
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The original exponential moment is the tilted original generating function.
These exact identities do not assume a law, a moment estimate or a limit. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientLaw
open WP Set Filter MeasureTheory
open scoped Topology

lemma markedF_analyticAt (P : PsiTheory) (g p : ℕ) (x : ℝ)
    (hx : x ∈ Ioo (0:ℝ) xCritical) : AnalyticAt ℝ (markedF P g p) x := by
  have ha := marked_generating_analytic_disk P g p (x:ℂ)
    (by simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1.le] using hx.2)
  exact ha.re_ofReal

lemma markedF_hasDerivAt (P : PsiTheory) (g p : ℕ) (x : ℝ)
    (hx : x ∈ Ioo (0:ℝ) xCritical) :
    HasDerivAt (markedF P g p) (markedF P g (p+1) x) x := by
  have ha := marked_generating_analytic_disk P g p (x:ℂ)
    (by simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1.le] using hx.2)
  change HasDerivAt (fun t : ℝ => (iteratedDeriv p (Phi P g) (t:ℂ)).re) _ x
  rw [markedF,iteratedDeriv_succ]
  exact ha.differentiableAt.hasDerivAt.real_of_complex

lemma markedLogF_analyticAt (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) :
    AnalyticAt ℝ (fun t => Real.log (markedF P g p t)) x :=
  (markedF_analyticAt P g p x hx).log
    (markedF_positive_cusp_weight P g p hp hs x ⟨hx.1.le,hx.2⟩)

lemma actual_centered_mgf_hasSum (P : PsiTheory) (g p : ℕ)
    (x μ σ u : ℝ) (hxt : x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical) :
    HasSum (fun k : ℕ => cuspMass P g p k x*Real.exp (u*((k:ℝ)-μ)/σ))
      (Real.exp (-μ*u/σ)*markedF P g p (x*Real.exp (u/σ))/markedF P g p x) := by
  have hsum := Complex.reCLM.hasSum
    (marked_generating_hasSum P g p ((x*Real.exp (u/σ):ℝ):ℂ)
      (by simpa only [Complex.norm_of_nonneg hxt.1.le] using hxt.2))
  have hsreal : HasSum (fun k => realCoeff (iteratedDeriv p (Phi P g)) k*
      (x*Real.exp (u/σ))^k) (markedF P g p (x*Real.exp (u/σ))) := by
    simpa only [Complex.reCLM_apply,Complex.mul_re,←Complex.ofReal_pow,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,realCoeff,markedF] using hsum
  have hs := (hsreal.mul_left (Real.exp (-μ*u/σ))).div_const (markedF P g p x)
  convert hs using 1
  funext k
  simp only [cuspMass,mul_pow,←Real.exp_nat_mul]
  have he : Real.exp (-μ*u/σ)*Real.exp ((k:ℝ)*(u/σ)) =
      Real.exp (u*((k:ℝ)-μ)/σ) := by
    rw [←Real.exp_add]
    congr 1
    ring
  calc
    _ = realCoeff (iteratedDeriv p (Phi P g)) k*x^k*
        (Real.exp (-μ*u/σ)*Real.exp ((k:ℝ)*(u/σ)))/markedF P g p x := by rw [he]; ring
    _ = _ := by ring

lemma actual_centered_mgf_log (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (x μ σ u : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hxt : x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical) :
    Real.log (∑' k : ℕ, cuspMass P g p k x*Real.exp (u*((k:ℝ)-μ)/σ)) =
      Real.log (markedF P g p (x*Real.exp (u/σ)))-Real.log (markedF P g p x)-μ*u/σ := by
  rw [(actual_centered_mgf_hasSum P g p x μ σ u hxt).tsum_eq,
    Real.log_div (mul_pos (Real.exp_pos _) (markedF_positive_cusp_weight P g p hp hs _
      ⟨hxt.1.le,hxt.2⟩)).ne' (markedF_positive_cusp_weight P g p hp hs _ ⟨hx.1.le,hx.2⟩).ne',
    Real.log_mul (Real.exp_pos _).ne' (markedF_positive_cusp_weight P g p hp hs _ ⟨hxt.1.le,hxt.2⟩).ne',
    Real.log_exp]
  ring

lemma tilt_domain_on_uIcc (x a : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hxa : x*Real.exp a ∈ Ioo (0:ℝ) xCritical) :
    ∀ s ∈ uIcc (0:ℝ) a, x*Real.exp s ∈ Ioo (0:ℝ) xCritical := by
  intro s hs
  refine ⟨mul_pos hx.1 (Real.exp_pos _),?_⟩
  rcases le_total (0:ℝ) a with ha | ha
  · rw [uIcc_of_le ha] at hs
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) hx.1.le).trans_lt hxa.2
  · rw [uIcc_of_ge ha] at hs
    have he : Real.exp s ≤ 1 := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hs.2
    exact (mul_le_of_le_one_right hx.1.le he).trans_lt hx.2

lemma actual_centered_mgf_integral (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (x μ σ u : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hxt : x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical) :
    Real.log (∑' k : ℕ, cuspMass P g p k x*Real.exp (u*((k:ℝ)-μ)/σ)) =
      ∫ s in (0:ℝ)..(u/σ), euler (fun t => Real.log (markedF P g p t)) (x*Real.exp s)-μ := by
  let f : ℝ → ℝ := fun t => Real.log (markedF P g p t)
  have hdomain := tilt_domain_on_uIcc x (u/σ) hx hxt
  have hd : ∀ s ∈ uIcc (0:ℝ) (u/σ), HasDerivAt (fun s => f (x*Real.exp s)-μ*s)
      (euler f (x*Real.exp s)-μ) s := by
    intro s hs'
    have hfa := markedLogF_analyticAt P g p hp hs _ (hdomain s hs')
    have h1 := hfa.differentiableAt.hasDerivAt.comp s ((Real.hasDerivAt_exp s).const_mul x)
    convert! h1.sub ((hasDerivAt_id s).const_mul μ) using 1
    simp only [mul_one,mul_comm,euler,f]
  have hc : ContinuousOn (fun s => euler f (x*Real.exp s)-μ) (uIcc (0:ℝ) (u/σ)) := by
    intro s hs'
    have hfa := markedLogF_analyticAt P g p hp hs _ (hdomain s hs')
    have ht : ContinuousAt (fun t : ℝ => x*Real.exp t) s := by fun_prop
    have hE : ContinuousAt (euler f) (x*Real.exp s) :=
      (analyticAt_id.mul hfa.deriv).continuousAt
    have hec := ContinuousAt.comp (f:=fun t : ℝ => x*Real.exp t) (g:=euler f) (x:=s) hE ht
    exact (hec.sub continuousAt_const).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [actual_centered_mgf_log P g p hp hs x μ σ u hx hxt]
  rw [hi]
  simp only [Real.exp_zero,mul_one,mul_zero,sub_zero,f]
  ring

end WP.V5.Stage1.CoefficientLaw
