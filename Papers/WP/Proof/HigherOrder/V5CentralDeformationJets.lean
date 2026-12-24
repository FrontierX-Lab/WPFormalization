import Papers.WP.Proof.HigherOrder.V5FixedCentralDeformation
import Papers.WP.Proof.Analysis.ExtractionPolynomialJets
set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open WP.Analysis Set Filter
open scoped Topology

def fixedCentralLog (L B:ℂ→ℂ) (t:ℝ) (z:ℂ) : ℂ :=
  ((((t:ℂ)*Complex.I)^3*z)*cubicPhaseQuotient L (((t:ℂ)*Complex.I)*z))+
    B (((t:ℂ)*Complex.I)*z)

lemma fixed_central_log_analytic (L B:ℂ→ℂ) (hL:AnalyticAt ℂ L 0) (hB:AnalyticAt ℂ B 0) (t:ℝ) :
    AnalyticAt ℂ (fixedCentralLog L B t) 0 := by
  have hH := analyticAt_dslope_zero _ (analyticAt_dslope_zero _ (analyticAt_dslope_zero L hL))
  have harg:AnalyticAt ℂ (fun z:ℂ=>((t:ℂ)*Complex.I)*z) 0 := by fun_prop
  have harg0:((t:ℂ)*Complex.I)*(0:ℂ)=0 := mul_zero _
  exact ((analyticAt_const.mul analyticAt_id).mul (hH.comp_of_eq harg harg0)).add
    (hB.comp_of_eq harg harg0)

lemma fixed_central_log_jets (L B:ℂ→ℂ) (hL:AnalyticAt ℂ L 0) (hB:AnalyticAt ℂ B 0)
    (t:ℝ) (n:ℕ) (hn:1 ≤ n) :
    WP.coeff (fixedCentralLog L B t) n=
      ((t:ℂ)*Complex.I)^(n+2)*WP.coeff L (n+2)+((t:ℂ)*Complex.I)^n*WP.coeff B n := by
  let c:ℂ := (t:ℂ)*Complex.I
  have hH:AnalyticAt ℂ (cubicPhaseQuotient L) 0 :=
    analyticAt_dslope_zero _ (analyticAt_dslope_zero _ (analyticAt_dslope_zero L hL))
  have ha:AnalyticAt ℂ (fun z:ℂ=>cubicPhaseQuotient L (c*z)) 0 :=
    hH.comp_of_eq (by fun_prop) (mul_zero c)
  have hb:AnalyticAt ℂ (fun z:ℂ=>B (c*z)) 0 := hB.comp_of_eq (by fun_prop) (mul_zero c)
  have hfun:(fun z:ℂ=>c*z)=(fun z=>z*c) := by funext z;ring
  have hjet:WP.coeff (fun z:ℂ=>c^3*z*cubicPhaseQuotient L (c*z)) n=
      c^(n+2)*WP.coeff L (n+2) := by
    have he:(fun z:ℂ=>c^3*z*cubicPhaseQuotient L (c*z))=
        (fun z:ℂ=>c^3*(z^1*cubicPhaseQuotient L (c*z))) := by funext z;ring
    rw [he,coeff_const_mul,coeff_id_pow_mul _ ha 1 n,ite_eq_left hn]
    rw [show (fun u:ℂ=>cubicPhaseQuotient L (c*u))=(fun u=>cubicPhaseQuotient L (u*c)) by
      funext u;rw [mul_comm c u],coeff_complex_scale_right,cubic_phase_quotient_coefficient L hL]
    have he1:n-1+3=n+2 := by omega
    rw [he1,←mul_assoc,←pow_add]
    congr 2
    omega
  have he:=congrArg (PowerSeries.coeff n) (taylor_add
    (f:=fun z:ℂ=>c^3*z*cubicPhaseQuotient L (c*z)) (g:=fun z:ℂ=>B (c*z))
    ((analyticAt_const.mul analyticAt_id).mul ha) hb)
  simp only [taylor_coeff,map_add] at he
  change WP.coeff (fixedCentralLog L B t) n=_ at he
  rw [he,hjet,show (fun u:ℂ=>B (c*u))=(fun u=>B (u*c)) by funext u;rw [mul_comm c u],
    coeff_complex_scale_right]

lemma extraction_exp_scaled_jets (p:ℕ) (x:ℝ) (w a:ℂ) (ha:a≠0) (E:ℂ→ℂ)
    (hE:AnalyticAt ℂ E 0) (hE0:E 0=0)
    (hjets:∀ n:ℕ, WP.coeff E n=a^n*Polynomial.eval₂ Complex.ofRealHom w (extractionLogPolynomial p x n))
    (n:ℕ) :
    WP.coeff (fun z:ℂ=>Complex.exp (E z)) n=
      a^n*Polynomial.eval₂ Complex.ofRealHom w (extractionExpPolynomial p x n) := by
  let G:ℂ→ℂ := fun u=>E (u*a⁻¹)
  have hG:AnalyticAt ℂ G 0 := hE.comp_of_eq (by fun_prop) (zero_mul _)
  have hG0:G 0=0 := by simpa only [G,zero_mul] using hE0
  have hGjets:∀ i:ℕ, i ≤ n → WP.coeff G i=
      Polynomial.eval₂ Complex.ofRealHom w (extractionLogPolynomial p x i) := by
    intro i _
    rw [show G=(fun u=>E (u*a⁻¹)) from rfl,coeff_complex_scale_right,hjets]
    simp only [inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero i ha),one_mul]
  have he := extractionExpPolynomial_eval_of_jets p x G w n hG hG0 hGjets
  have hfun:(fun u:ℂ=>Complex.exp (G u))=(fun u:ℂ=>(fun z:ℂ=>Complex.exp (E z)) (u*a⁻¹)) := rfl
  rw [hfun,coeff_complex_scale_right (fun z:ℂ=>Complex.exp (E z)) (a⁻¹) n] at he
  have he' := congrArg (fun c:ℂ=>a^n*c) he
  simpa only [inv_pow,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero n ha),one_mul] using he'
end WP.HigherOrder.V5
