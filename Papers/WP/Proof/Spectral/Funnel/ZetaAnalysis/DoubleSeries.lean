import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.WaistDerivative

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelZeta
open Complex Set Filter

/-- The actual two-index geometric expansion, with k+1>=1 throughout. -/
def waistDoubleTerm (s : ℝ) (z : ℂ) (j k : ℕ) : ℂ :=
  Complex.exp (-((z+(j:ℂ))*((k+1:ℕ):ℂ)*(s:ℂ)))

lemma waist_double_norm (s : ℝ) (z : ℂ) (j k : ℕ) :
    ‖waistDoubleTerm s z j k‖=Real.exp (-(z.re+(j:ℝ))*((k+1:ℕ):ℝ)*s) := by
  unfold waistDoubleTerm
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]
  ring

lemma waist_double_norm_bound (s : ℝ) (hs : 0<s) (z : ℂ) (j k : ℕ) :
    ‖waistDoubleTerm s z j k‖≤(Real.exp (-s))^j*(Real.exp (-z.re*s))^(k+1) := by
  have he : (Real.exp (-s))^j*(Real.exp (-z.re*s))^(k+1)=
      Real.exp (-(j:ℝ)*s-z.re*((k+1:ℕ):ℝ)*s) := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
    congr 1
    ring
  rw [waist_double_norm,he]
  apply Real.exp_le_exp.mpr
  have h : 0≤(j:ℝ)*(k:ℝ)*s := by positivity
  push_cast
  nlinarith

lemma waist_double_summable (s : ℝ) (hs : 0<s) (z : ℂ) (hz : z∈rightHalfPlane 0) :
    Summable (fun p:ℕ×ℕ=>waistDoubleTerm s z p.1 p.2) := by
  have hr : Real.exp (-s)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha : Real.exp (-z.re*s)<1 := Real.exp_lt_one_iff.mpr (by
    have h : 0<z.re := hz
    nlinarith)
  have hq := summable_geometric_of_lt_one (Real.exp_pos (-s)).le hr
  have hp : Summable (fun k:ℕ=>(Real.exp (-z.re*s))^(k+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (Real.exp_pos _).le ha)
  have hm : Summable (fun p:ℕ×ℕ=>(Real.exp (-s))^p.1*(Real.exp (-z.re*s))^(p.2+1)) := by
    apply (summable_prod_of_nonneg (fun _=>by positivity)).mpr
    refine ⟨fun j=>by simpa only using hp.mul_left ((Real.exp (-s))^j),?_⟩
    simp_rw [tsum_mul_left]
    exact hq.mul_right _
  exact hm.of_norm_bounded (fun p=>waist_double_norm_bound s hs z p.1 p.2)

lemma waist_double_row_sum (s : ℝ) (hs : 0<s) (z : ℂ) (hz : z∈rightHalfPlane 0) (j : ℕ) :
    (∑'k:ℕ,waistDoubleTerm s z j k)=
      Complex.exp (-((z+(j:ℂ))*(s:ℂ)))/(1-Complex.exp (-((z+(j:ℂ))*(s:ℂ)))) := by
  let a := Complex.exp (-((z+(j:ℂ))*(s:ℂ)))
  have ha : ‖a‖<1 := by
    apply (waist_exponential_norm_le_first s hs j z).trans_lt
    apply Real.exp_lt_one_iff.mpr
    have h : 0<z.re := hz
    nlinarith
  have h := ((hasSum_geometric_of_norm_lt_one ha).mul_left a).tsum_eq
  calc
    _ = ∑'k:ℕ,a*a^k := by
      apply tsum_congr
      intro k
      rw [←pow_succ']
      dsimp only [a]
      rw [←Complex.exp_nat_mul]
      unfold waistDoubleTerm
      congr 1
      ring
    _ = _ := by simpa only [div_eq_mul_inv] using h

lemma waist_double_column_sum (s : ℝ) (hs : 0<s) (z : ℂ) (k : ℕ) :
    (∑'j:ℕ,waistDoubleTerm s z j k)=
      Complex.exp (-z*((k+1:ℕ):ℂ)*(s:ℂ))/(1-Complex.exp (-(((k+1:ℕ):ℂ)*(s:ℂ)))) := by
  let a := Complex.exp (-(((k+1:ℕ):ℂ)*(s:ℂ)))
  have ha : ‖a‖<1 := by
    dsimp [a]
    rw [Complex.norm_exp]
    simp only [Complex.neg_re,Complex.mul_re,Complex.natCast_re,Complex.ofReal_re,
      Complex.natCast_im,Complex.ofReal_im,mul_zero,sub_zero]
    apply Real.exp_lt_one_iff.mpr
    have hk : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
    nlinarith
  have h := ((hasSum_geometric_of_norm_lt_one ha).mul_left
    (Complex.exp (-z*((k+1:ℕ):ℂ)*(s:ℂ)))).tsum_eq
  calc
    _ = ∑'j:ℕ,Complex.exp (-z*((k+1:ℕ):ℂ)*(s:ℂ))*a^j := by
      apply tsum_congr
      intro j
      dsimp only [a]
      rw [←Complex.exp_nat_mul,←Complex.exp_add]
      unfold waistDoubleTerm
      congr 1
      ring
    _ = _ := by simpa only [div_eq_mul_inv] using h

/-- The source k-series is obtained by honest absolute two-index summation. -/
theorem waist_geometric_series_reindex (s : ℝ) (hs : 0<s) (z : ℂ) (hz : z∈rightHalfPlane 0) :
    (∑'j:ℕ,Complex.exp (-((z+(j:ℂ))*(s:ℂ)))/(1-Complex.exp (-((z+(j:ℂ))*(s:ℂ)))))=
      ∑'k:ℕ,Complex.exp (-z*((k+1:ℕ):ℂ)*(s:ℂ))/(1-Complex.exp (-(((k+1:ℕ):ℂ)*(s:ℂ)))) := by
  calc
    _ = ∑'j:ℕ,∑'k:ℕ,waistDoubleTerm s z j k :=
      tsum_congr (fun j=>(waist_double_row_sum s hs z hz j).symm)
    _ = ∑'k:ℕ,∑'j:ℕ,waistDoubleTerm s z j k := (waist_double_summable s hs z hz).tsum_comm.symm
    _ = _ := tsum_congr (fun k=>waist_double_column_sum s hs z k)

/-- EXACT printed elementary logarithmic derivative, with both waist
orientations and every positive repetition. -/
theorem waist_logDeriv_eq_source_series (s : ℝ) (hs : 0<s) (z : ℂ) (hz : z∈rightHalfPlane 0) :
    logDeriv (waistFactor s) z=waistLogSeries s z := by
  rw [waist_logDeriv_eq_tsum s hs z hz]
  unfold waistLogSeries
  simp_rw [mul_div_assoc]
  rw [tsum_mul_left,tsum_mul_left,waist_geometric_series_reindex s hs z hz]

end WP.V5.Spectral.ModelZeta
