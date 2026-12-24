import Papers.WP.Proof.Analysis.SmallDiskComparison
import Papers.WP.Proof.Analysis.TinyCircleCoefficient

/-! A linear-exponential real error transfers to a fixed complex disk. This
allows a whole small-density origin regime to be handled by one Cauchy circle
once the true Q loss is controlled exponentially. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma fixed_small_disk_comparison_gevrey_one (F M:ℂ→ℂ)
    (ρ D E a d h:ℝ) (_hρ:0<ρ) (hD:0<D) (hE:0<E) (ha:0<a) (hd:0<d)
    (hdr:d≤ρ/18) (hda:36*D*d≤a) (hh:1≤h)
    (hF:AnalyticOnNhd ℂ F (Metric.ball 0 ρ))
    (hM:AnalyticOnNhd ℂ M (Metric.ball 0 ρ))
    (hMb:∀z:ℂ,‖z‖≤ρ→‖M z‖≤D*Real.exp (D*h*‖z‖))
    (hpos:∀z:ℂ,‖z‖≤ρ→‖F z‖≤‖F (‖z‖:ℂ)‖)
    (herr:∀x∈Icc (0:ℝ) ρ,M (x:ℂ)≠0 ∧ ‖F (x:ℂ)/M (x:ℂ)-1‖≤E*Real.exp (-a*h))
    (w:ℂ) (hw:‖w‖≤d/4):
    ‖F w-M w‖≤((E+2)*D)*Real.exp (-(a/4)*h):=by
  have hhp:0<h:=by linarith
  let r : ℝ := d
  have hr : 0 < r := hd
  have hrle : r ≤ d := le_rfl
  have h9r:9*r≤ρ:=by nlinarith
  let Q:ℝ:=D*h*(9*r)
  let C:ℝ:=(E+2)*D
  have hC:0<C:=by dsimp[C];positivity
  have hexp0:Real.exp (-a*h)≤1:=by
    exact (Real.exp_le_exp.mpr (by nlinarith[hhp.le])).trans_eq Real.exp_zero
  have heq(x:ℝ)(hx:x∈Icc (0:ℝ) ρ):
      ‖F (x:ℂ)-M (x:ℂ)‖≤E*Real.exp (-a*h)*‖M (x:ℂ)‖:=by
    have he:F (x:ℂ)-M (x:ℂ)=M (x:ℂ)*(F (x:ℂ)/M (x:ℂ)-1):=by field_simp[(herr x hx).1]
    rw[he,norm_mul]
    have ht:=mul_le_mul_of_nonneg_left (herr x hx).2 (norm_nonneg (M (x:ℂ)))
    nlinarith
  have hFreal(x:ℝ)(hx:x∈Icc (0:ℝ) ρ):‖F (x:ℂ)‖≤(E+1)*‖M (x:ℂ)‖:=by
    have he:=heq x hx
    have ht:=norm_sub_norm_le (F (x:ℂ)) (M (x:ℂ))
    have hε:=mul_le_mul_of_nonneg_left hexp0 hE.le
    have hmul:=mul_le_mul_of_nonneg_right hε (norm_nonneg (M (x:ℂ)))
    nlinarith
  have hdisk:∀z:ℂ,‖z‖<9*r→‖F z-M z‖≤C*Real.exp Q:=by
    intro z hz
    have hzρ:‖z‖≤ρ:=hz.le.trans h9r
    have ht:‖M z‖≤D*Real.exp Q:=by
      apply (hMb z hzρ).trans
      apply mul_le_mul_of_nonneg_left _ hD.le
      apply Real.exp_le_exp.mpr
      dsimp only[Q]
      nlinarith[mul_pos hD hhp]
    have htr:‖M (‖z‖:ℂ)‖≤D*Real.exp Q:=by
      have ht':=hMb (‖z‖:ℂ) (by simpa only[Complex.norm_of_nonneg (norm_nonneg z)] using hzρ)
      rw[Complex.norm_of_nonneg (norm_nonneg z)] at ht'
      apply ht'.trans
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact Real.exp_le_exp.mpr (by dsimp only[Q];nlinarith[mul_pos hD hhp])
    have hf:‖F z‖≤(E+1)*(D*Real.exp Q):=
      (hpos z hzρ).trans ((hFreal ‖z‖ ⟨norm_nonneg z,hzρ⟩).trans
        (mul_le_mul_of_nonneg_left htr (by linarith:0≤E+1)))
    have he:=norm_sub_le (F z) (M z)
    dsimp only[C]
    nlinarith
  have hslit:∀x:ℝ,x∈Icc (0:ℝ) r→‖F (x:ℂ)-M (x:ℂ)‖≤C*Real.exp (-a*h+Q):=by
    intro x hx
    have hxρ:x∈Icc (0:ℝ) ρ:=⟨hx.1,by nlinarith[hr.le,hx.2]⟩
    have hm:‖M (x:ℂ)‖≤D*Real.exp Q:=by
      have ht:=hMb (x:ℂ) (by rw[Complex.norm_of_nonneg hx.1];exact hxρ.2)
      rw[Complex.norm_of_nonneg hx.1] at ht
      apply ht.trans
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact Real.exp_le_exp.mpr (by
        dsimp only[Q]
        exact mul_le_mul_of_nonneg_left (show x≤9*r by nlinarith[hx.2,hr.le]) (mul_pos hD hhp).le)
    calc
      _≤E*Real.exp (-a*h)*‖M (x:ℂ)‖:=heq x hxρ
      _≤E*Real.exp (-a*h)*(D*Real.exp Q):=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _=(E*D)*Real.exp (-a*h+Q):=by rw[Real.exp_add];ring
      _≤C*Real.exp (-a*h+Q):=by
        dsimp only[C]
        have ht:=Real.exp_pos (-a*h+Q)
        nlinarith
  have hsmall:‖w‖≤r/4:=hw
  have hfa:AnalyticOnNhd ℂ (fun z=>F z-M z) (Metric.ball 0 (9*r)):=
    (hF.sub hM).mono (Metric.ball_subset_ball h9r)
  have ht:=segment_slit_exponential_transfer (fun z=>F z-M z) r C a (h^2) Q hr hC ha.le (sq_nonneg h) hfa hdisk (by simpa only [Real.sqrt_sq hhp.le] using hslit) w hsmall
  simp only [Real.sqrt_sq hhp.le] at ht
  have hQ : Q ≤ a/4*h := by
    have ht := mul_le_mul_of_nonneg_right hda hhp.le
    dsimp only [Q,r]
    nlinarith
  exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le)

/-- Cauchy loss is absorbed by the factorial normalization on a fixed circle.
The normalizer's exponential loss remains explicit in the resulting rate. -/
lemma fixed_circle_coefficient_error_bound (F M : ℂ → ℂ)
    (h r C a b κ Qnorm : ℝ) (k : ℕ)
    (hh : 0 < h) (hr : 0 < r) (hC : 0 ≤ C) (_hκ : 0 ≤ κ) (hκr : κ ≤ 2*r)
    (hk : (k:ℝ) ≤ κ*h)
    (hQ : (Real.exp (-b*h)/4)*(2*h)^k/(k.factorial:ℝ) ≤ Qnorm)
    (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 r))
    (hM : AnalyticOnNhd ℂ M (Metric.closedBall 0 r))
    (hbound : ∀ z : ℂ, ‖z‖ ≤ r → ‖F z-M z‖ ≤ C*Real.exp (-a*h)) :
    ‖WP.coeff F k-WP.coeff M k‖/Qnorm ≤ 4*C*Real.exp (-(a-b)*h) := by
  have hfac : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hQpos : 0 < Qnorm := lt_of_lt_of_le (by positivity) hQ
  have hF0 : AnalyticAt ℂ F 0 := hF 0 (Metric.mem_closedBall_self hr.le)
  have hM0 : AnalyticAt ℂ M 0 := hM 0 (Metric.mem_closedBall_self hr.le)
  have hcoef : WP.coeff (fun z : ℂ => F z-M z) k = WP.coeff F k-WP.coeff M k := by
    have he := congrArg (PowerSeries.coeff k) (taylor_sub hF0 hM0)
    simpa only [taylor_coeff,map_sub] using he
  have hc := coeff_norm_le_circle_bound (fun z : ℂ => F z-M z) r (C*Real.exp (-a*h)) hr
    (hF.sub hM).differentiableOn (fun z hz => hbound z (by
      exact (show ‖z‖ = r by simpa only [Metric.mem_sphere,dist_zero_right] using hz).le)) k
  rw [hcoef] at hc
  have hkr : (k.factorial:ℝ) ≤ (2*h*r)^k := by
    have hkp : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    have hk' : (k:ℝ) ≤ 2*h*r := hk.trans (by nlinarith [mul_le_mul_of_nonneg_right hκr hh.le])
    exact hkp.trans (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' k)
  have hQr : Real.exp (-b*h)/4 ≤ Qnorm*r^k := by
    calc
      _ = (Real.exp (-b*h)/4)*(k.factorial:ℝ)/(k.factorial:ℝ) := by field_simp
      _ ≤ (Real.exp (-b*h)/4)*(2*h*r)^k/(k.factorial:ℝ) := by gcongr
      _ = ((Real.exp (-b*h)/4)*(2*h)^k/(k.factorial:ℝ))*r^k := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ (pow_nonneg hr.le k)
  calc
    _ ≤ (C*Real.exp (-a*h)/r^k)/Qnorm := div_le_div_of_nonneg_right hc hQpos.le
    _ = (C*Real.exp (-a*h))/(Qnorm*r^k) := by ring
    _ ≤ (C*Real.exp (-a*h))/(Real.exp (-b*h)/4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hQr
    _ = (4*C)*(Real.exp (-a*h)/Real.exp (-b*h)) := by ring
    _ = _ := by rw [←Real.exp_sub]; congr 2; ring
end WP.Analysis.V5
