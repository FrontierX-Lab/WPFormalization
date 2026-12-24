import Papers.WP.Proof.Analysis.V5FiniteOriginResidualBound
import Papers.WP.Proof.HigherOrder.V5SmallIndexPoissonRemainder
import Papers.WP.Proof.HigherOrder.PhaseFamilyModel

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries WP.Analysis.V5

lemma poisson_coefficient_sub (h : ℝ) (k : ℕ) (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    poissonCoefficientOperator h k (fun z => f z-g z) =
      poissonCoefficientOperator h k f-poissonCoefficientOperator h k g := by
  have he : (fun z : ℂ => f z-g z) = (fun z => f z+(-1)*g z) := by funext z;ring
  rw [he,poisson_coefficient_add h k f (fun z : ℂ => (-1)*g z) hf (analyticAt_const.mul hg),poissonCoefficientOperator_const_mul]
  ring

lemma quarter_window_quadratic_bound (h : ℝ) (hh : 1 ≤ h) (k : ℕ)
    (hk : (k:ℝ) ≤ Real.rpow h (1/4:ℝ)) : ((k:ℝ)+1)^2 ≤ 4*h := by
  have hs : 0 ≤ Real.sqrt h := Real.sqrt_nonneg _
  have he : Real.sqrt h^2 = h := Real.sq_sqrt (zero_le_one.trans hh)
  have h1 : 1 ≤ Real.sqrt h := by nlinarith
  have hks : (k:ℝ) ≤ Real.sqrt h := by
    apply hk.trans
    rw [Real.rpow_eq_pow,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma phase_family_linear_factor (S : ℂ → ℂ) (A : ℕ → ℂ → ℂ) (h : ℝ) (K : ℕ) :
    phaseFamilyModel S A h K = (fun z : ℂ => Complex.exp (((2*h:ℝ):ℂ)*z)*
      (Complex.exp ((h:ℂ)*(S z-2*z))*finiteOriginMultiplier A h K z)) := by
  funext z
  unfold phaseFamilyModel finiteOriginMultiplier
  rw [←mul_assoc,←Complex.exp_add]
  congr 1
  push_cast
  congr 1
  ring

lemma finite_origin_coefficient_bound (S : ℂ → ℂ) (A : ℕ → ℂ → ℂ) (rf Cf Bf : ℝ)
    (hrf : 0 < rf) (hCf : 0 < Cf) (hBf : 0 < Bf)
    (hS : AnalyticOnNhd ℂ S (Metric.closedBall 0 rf)) (hS0 : S 0 = 0) (hSd : deriv S 0 = 2)
    (hA : ∀ j, AnalyticOnNhd ℂ (A j) (Metric.closedBall 0 rf))
    (hAb : ∀ j z, ‖z‖ ≤ rf → ‖A j z‖ ≤ Cf*Bf^j*(j.factorial:ℝ))
    (hA00 : A 0 0 = 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ h : ℝ, H ≤ h →
      ∀ k : ℕ, (k:ℝ) ≤ Real.rpow h (1/4:ℝ) →
        ‖(k.factorial:ℂ)/(((2*h:ℝ):ℂ)^k)*WP.coeff (phaseFamilyModel S A h K) k-
          (1+((WP.coeff S 2/4)*(k:ℂ)*((k:ℂ)-1)+(WP.coeff (A 0) 1/2)*(k:ℂ)+A 1 0)/(h:ℂ))‖ ≤
            C*((k:ℝ)+1)^4/h^2 := by
  obtain ⟨r,Cr,Dr,hr,hrrf,hCr,hDr,hres⟩ := finite_origin_residual_bound S A rf Cf Bf hrf hCf hBf hS hS0 hSd hA hAb hA00 K hK
  let H := max 1 (4/r^2)
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨10*Cr*Real.exp (6*Dr),H,by positivity,hH,?_⟩
  intro h hh k hk
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  have hhp : 0 < h := hH.trans_le hh
  have hlarge : 4/r^2 ≤ h := (le_max_right _ _).trans hh
  have hquad := quarter_window_quadratic_bound h hh1 k hk
  obtain ⟨hEa,hEb⟩ := hres h hh1
  have hb := small_index_poisson_remainder_bound h r Cr Dr hh1 hr hCr.le hDr.le hlarge k hquad
    (finiteOriginResidual S A h K) hEa (by
      intro z hz
      exact hEb z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz))
  let f : ℂ → ℂ := fun z => Complex.exp ((h:ℂ)*(S z-2*z))*finiteOriginMultiplier A h K z
  let poly : ℂ → ℂ := fun z => 1+(h:ℂ)*WP.coeff S 2*z^2+WP.coeff (A 0) 1*z+A 1 0/(h:ℂ)
  have hzero : (0:ℂ) ∈ Metric.closedBall 0 r := by simp [hr.le]
  have hpoly : AnalyticAt ℂ poly 0 := by dsimp [poly];fun_prop
  have hfa : AnalyticAt ℂ f 0 := by
    apply ((hEa 0 hzero).add hpoly).congr
    filter_upwards with z
    dsimp [f,poly,finiteOriginResidual]
    ring
  change ‖poissonCoefficientOperator (2*h) k (fun z => f z-poly z)‖ ≤ _ at hb
  rw [poisson_coefficient_sub (2*h) k f poly hfa hpoly,
    small_index_retained_poisson_polynomial h hhp k (WP.coeff S 2) (WP.coeff (A 0) 1) (A 1 0)] at hb
  have hop : poissonCoefficientOperator (2*h) k f =
      (k.factorial:ℂ)/(((2*h:ℝ):ℂ)^k)*WP.coeff (phaseFamilyModel S A h K) k := by
    unfold poissonCoefficientOperator
    rw [phase_family_linear_factor S A h K]
  rw [hop] at hb
  exact hb

end WP.HigherOrder.V5
