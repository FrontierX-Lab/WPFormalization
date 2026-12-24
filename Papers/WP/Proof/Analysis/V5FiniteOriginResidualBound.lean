import Papers.WP.Proof.Analysis.V5LocalTaylorBounds
import Papers.WP.Proof.Analysis.V5FiniteAmplitudePointBounds
import Papers.WP.Proof.Analysis.V5FiniteAmplitudeTail
import Papers.WP.Proof.Analysis.V5FiniteModelExponentialError

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.Analysis.V5
open Set PowerSeries

def finiteOriginResidual (S : ℂ → ℂ) (A : ℕ → ℂ → ℂ) (h : ℝ) (K : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((h:ℂ)*(S z-2*z))*finiteOriginMultiplier A h K z-
    (1+(h:ℂ)*WP.coeff S 2*z^2+WP.coeff (A 0) 1*z+A 1 0/(h:ℂ))

lemma finite_origin_residual_bound (S : ℂ → ℂ) (A : ℕ → ℂ → ℂ) (rf Cf Bf : ℝ)
    (hrf : 0 < rf) (hCf : 0 < Cf) (hBf : 0 < Bf)
    (hS : AnalyticOnNhd ℂ S (Metric.closedBall 0 rf)) (hS0 : S 0 = 0) (hSd : deriv S 0 = 2)
    (hA : ∀ j, AnalyticOnNhd ℂ (A j) (Metric.closedBall 0 rf))
    (hAb : ∀ j z, ‖z‖ ≤ rf → ‖A j z‖ ≤ Cf*Bf^j*(j.factorial:ℝ))
    (hA00 : A 0 0 = 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ r C D : ℝ, 0 < r ∧ r ≤ rf ∧ 0 < C ∧ 0 < D ∧
      ∀ h : ℝ, 1 ≤ h → AnalyticOnNhd ℂ (finiteOriginResidual S A h K) (Metric.closedBall 0 r) ∧
      ∀ z : ℂ, ‖z‖ ≤ r → ‖finiteOriginResidual S A h K z‖ ≤
        C*(h*‖z‖^3+h^2*‖z‖^4+‖z‖^2+‖z‖/h+1/h^2)*Real.exp (D*h*‖z‖^2+D*‖z‖) := by
  have hzero : (0:ℂ) ∈ Metric.closedBall 0 rf := by simp [hrf.le]
  obtain ⟨rS,CS,hrS,hCS,_hST,hSb⟩ := analytic_local_taylor_bound S (hS 0 hzero) 3
  obtain ⟨r0,C0,hr0,hC0,_hAT,hA0b⟩ := analytic_local_taylor_bound (A 0) (hA 0 0 hzero) 2
  obtain ⟨r1,C1,hr1,hC1,_hA1T,hA1b⟩ := analytic_local_taylor_bound (A 1) (hA 1 0 hzero) 1
  let s2 := WP.coeff S 2
  let d := WP.coeff (A 0) 1
  let ell := A 1 0
  let N := ∑ n ∈ Finset.range (K-1), Cf*Bf^(n+2)*((n+2).factorial:ℝ)
  have hN : 0 ≤ N := by dsimp [N];positivity
  let Cb := 1+CS+C0+C1+N+‖s2‖+‖d‖+‖ell‖
  have hs2 : 0 ≤ ‖s2‖ := norm_nonneg _
  have hd : 0 ≤ ‖d‖ := norm_nonneg _
  have hell : 0 ≤ ‖ell‖ := norm_nonneg _
  have hCb : 1 ≤ Cb := by dsimp [Cb];linarith
  have hCSCb : CS ≤ Cb := by dsimp [Cb];linarith
  have hC0Cb : C0 ≤ Cb := by dsimp [Cb];linarith
  have hC1Cb : C1 ≤ Cb := by dsimp [Cb];linarith
  have hNCb : N ≤ Cb := by dsimp [Cb];linarith
  have hdCb : ‖d‖ ≤ Cb := by dsimp [Cb];linarith
  have hellCb : ‖ell‖ ≤ Cb := by dsimp [Cb];linarith
  have hphaseCb : ‖s2‖+CS ≤ Cb := by dsimp [Cb];linarith
  let Cbig := 6*Cb
  have hCbig : 0 < Cbig := by dsimp [Cbig];linarith
  have hCbBig : Cb ≤ Cbig := by dsimp [Cbig];linarith
  let r := min rS (min r0 (min r1 (min rf 1)))
  have hr : 0 < r := lt_min hrS (lt_min hr0 (lt_min hr1 (lt_min hrf zero_lt_one)))
  have hrS' : r ≤ rS := min_le_left _ _
  have hr0' : r ≤ r0 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1' : r ≤ r1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrf' : r ≤ rf := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hrOne : r ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hcS0 : WP.coeff S 0 = 0 := by simp [WP.coeff,hS0]
  have hcS1 : WP.coeff S 1 = 2 := by simpa only [WP.coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] using hSd
  have hcA0 : WP.coeff (A 0) 0 = 1 := by simp [WP.coeff,hA00]
  have hcA1 : WP.coeff (A 1) 0 = ell := by simp [WP.coeff,ell]
  have hSjet : ∀ z : ℂ, (∑ i ∈ Finset.range 3, WP.coeff S i*z^i) = 2*z+s2*z^2 := by
    intro z
    norm_num [Finset.sum_range_succ,hcS0,hcS1,s2]
  have hA0jet : ∀ z : ℂ, (∑ i ∈ Finset.range 2, WP.coeff (A 0) i*z^i) = 1+d*z := by
    intro z
    simp [Finset.sum_range_succ,hcA0,d]
  have hA1jet : ∀ z : ℂ, (∑ i ∈ Finset.range 1, WP.coeff (A 1) i*z^i) = ell := by
    intro z
    simp [hcA1]
  refine ⟨r,Cbig^3+2*Cbig^2+Cbig,Cbig,hr,hrf',by positivity,hCbig,?_⟩
  intro h hh
  have hhp : 0 < h := zero_lt_one.trans_le hh
  have hhnorm : ‖(h:ℂ)‖ = h := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hhp]
  refine ⟨?_,?_⟩
  · intro z hz
    have hzf : z ∈ Metric.closedBall (0:ℂ) rf := Metric.closedBall_subset_closedBall hrf' hz
    unfold finiteOriginResidual finiteOriginMultiplier
    apply AnalyticAt.sub
    · apply AnalyticAt.mul
      · exact (analyticAt_const.mul ((hS z hzf).sub (analyticAt_const.mul analyticAt_id))).cexp
      · apply Finset.analyticAt_fun_sum
        intro j hj
        exact analyticAt_const.mul (hA j z hzf)
    · fun_prop
  · intro z hz
    let R := ‖z‖
    have hR : 0 ≤ R := norm_nonneg _
    have hR1 : R ≤ 1 := hz.trans hrOne
    have hSz := hSb z (hz.trans hrS')
    rw [hSjet z] at hSz
    have hAz0 := hA0b z (hz.trans hr0')
    rw [hA0jet z] at hAz0
    have hAz1 := hA1b z (hz.trans hr1')
    rw [hA1jet z] at hAz1
    simp only [pow_one] at hAz1
    let tail := ∑ n ∈ Finset.range (K-1), (h:ℂ)⁻¹^(n+2)*A (n+2) z
    have htail : ‖tail‖ ≤ Cb/h^2 := by
      have ht := finite_amplitude_tail_norm A h hh K z
        (fun n => Cf*Bf^(n+2)*((n+2).factorial:ℝ)) (by intro n hn;positivity)
        (fun n hn => hAb (n+2) z (hz.trans hrf'))
      exact ht.trans (div_le_div_of_nonneg_right hNCb (by positivity))
    have hT := finite_amplitude_point_bounds h Cb hh hCb z (A 0 z) (A 1 z) tail d ell hR1 hdCb hellCb
      (hAz0.trans (mul_le_mul_of_nonneg_right hC0Cb (by positivity)))
      (hAz1.trans (mul_le_mul_of_nonneg_right hC1Cb (norm_nonneg _))) htail
    let T := finiteOriginMultiplier A h K z
    have hTsplit : T = A 0 z+A 1 z/(h:ℂ)+tail := finite_origin_multiplier_split A h K hK z
    rw [←hTsplit] at hT
    let w := (h:ℂ)*(S z-2*z)
    let u := (h:ℂ)*s2*z^2
    let v := d*z+ell/(h:ℂ)
    have hSR : ‖S z-2*z‖ ≤ (‖s2‖+CS)*R^2 := by
      have he : S z-2*z = (S z-(2*z+s2*z^2))+s2*z^2 := by ring
      rw [he]
      calc
        _ ≤ ‖S z-(2*z+s2*z^2)‖+‖s2*z^2‖ := norm_add_le _ _
        _ ≤ CS*R^3+‖s2‖*R^2 := by rw [norm_mul,norm_pow];exact add_le_add hSz le_rfl
        _ ≤ _ := by
          have hr3 : R^3 ≤ R^2 := pow_le_pow_of_le_one hR hR1 (by omega)
          nlinarith [mul_le_mul_of_nonneg_left hr3 hCS.le]
    have hw : ‖w‖ ≤ Cbig*h*R^2 := by
      dsimp [w]
      rw [norm_mul,hhnorm]
      calc
        _ ≤ h*((‖s2‖+CS)*R^2) := mul_le_mul_of_nonneg_left hSR hhp.le
        _ ≤ h*(Cbig*R^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hphaseCb.trans hCbBig) (sq_nonneg R)) hhp.le
        _ = _ := by ring
    have hu : ‖u‖ ≤ Cbig*h*R^2 := by
      dsimp [u]
      rw [norm_mul,norm_mul,hhnorm,norm_pow]
      have hsC : ‖s2‖ ≤ Cbig := (by linarith [hphaseCb] : ‖s2‖ ≤ Cb).trans hCbBig
      change h*‖s2‖*R^2 ≤ Cbig*h*R^2
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsC hhp.le)
        (sq_nonneg R)).trans_eq (by ring)
    have hwres : ‖w-u‖ ≤ Cbig*h*R^3 := by
      have he : w-u = (h:ℂ)*(S z-(2*z+s2*z^2)) := by dsimp [w,u];ring
      rw [he,norm_mul,hhnorm]
      calc
        _ ≤ h*(CS*R^3) := mul_le_mul_of_nonneg_left hSz hhp.le
        _ ≤ h*(Cbig*R^3) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hCSCb.trans hCbBig) (pow_nonneg hR 3)) hhp.le
        _ = _ := by ring
    have he := finite_model_exponential_error h R Cbig hhp hR hCbig.le w T u v hw hu hwres
      hT.1 hT.2.1 (by convert hT.2.2 using 1;congr 1;dsimp [v];ring)
    have hident : finiteOriginResidual S A h K z = Complex.exp w*T-(1+u+v) := by
      dsimp [finiteOriginResidual,w,T,u,v,s2,d,ell]
      ring
    rw [hident]
    apply he.trans
    gcongr
    have hznonneg : 0 ≤ Cbig*‖z‖ := mul_nonneg hCbig.le (norm_nonneg _)
    dsimp [R]
    linarith

end WP.Analysis.V5
