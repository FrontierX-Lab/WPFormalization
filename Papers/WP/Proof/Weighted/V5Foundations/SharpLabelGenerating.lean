import Papers.WP.Proof.Weighted.V5Foundations.SharpBinomialPeak
/-! The literal label generating estimate with the source square-root loss,
retaining the same xi power and negative real exponent. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsLabelEntropyProof
open Set

lemma label_generating_sharp (A D x:ℝ) (I R N k s:ℕ)
    (hA:0≤A) (hx:0<x) (_hx1:x≤1) (hs:s≤k)
    (hIR:I+R≤N) (hR:3*R≤2*N)
    (hgen:A^2*x^(2*s)≤(1+x)^(I+2*R))
    (hmean:(1+x)^N≤D*x^k) :
    A≤D*x^(k-s)*(1+x)^(-(N:ℝ)/6) := by
  have hb : 1≤1+x := by linarith
  have hbp : 0<1+x := by linarith
  have hhalf : A*x^s≤(1+x)^(5*(N:ℝ)/6) := by
    apply (sq_le_sq₀ (by positivity) (Real.rpow_nonneg hbp.le _)).mp
    calc
      _=A^2*x^(2*s) := by ring
      _≤(1+x)^(I+2*R) := hgen
      _≤(1+x)^(5*(N:ℝ)/3) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hb
        have he : 3*(I+2*R)≤5*N := by omega
        have heR : (3:ℝ)*((I+2*R:ℕ):ℝ)≤5*(N:ℝ) := by exact_mod_cast he
        nlinarith
      _=((1+x)^(5*(N:ℝ)/6))^2 := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hbp.le]
        congr 1
        ring
  have hpre : A*x^s*(1+x)^((N:ℝ)/6)≤D*x^k := by
    calc
      _≤(1+x)^(5*(N:ℝ)/6)*(1+x)^((N:ℝ)/6) :=
        mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hbp.le _)
      _=(1+x)^N := by
        rw [← Real.rpow_add hbp,← Real.rpow_natCast]
        congr 1
        ring
      _≤D*x^k := hmean
  have hxk : x^k=x^(k-s)*x^s := by rw [← pow_add,Nat.sub_add_cancel hs]
  have hcancel : A*(1+x)^((N:ℝ)/6)≤D*x^(k-s) := by
    apply (mul_le_mul_iff_right₀ (pow_pos hx s)).mp
    rw [hxk] at hpre
    convert hpre using 1 <;> ring
  have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos hbp ((N:ℝ)/6))).mpr hcancel
  convert hdiv using 1
  rw [show -(N:ℝ)/6= -((N:ℝ)/6) by ring,Real.rpow_neg hbp.le]
  rfl

lemma label_entropy_sharp_positive (I R N k s:ℕ) (hk:1≤k)
    (hN:2*k≤N) (hIR:I+R≤N) (hR:3*R≤2*N) (hs:s≤k) :
    let x := (k:ℝ)/(N-k:ℕ)
    weightedLabelSum I R s/(N.choose k:ℝ)≤
      Real.exp 3*Real.sqrt ((k:ℝ)+1)*x^(k-s)*(1+x)^(-(N:ℝ)/6) := by
  dsimp only
  let x := (k:ℝ)/(N-k:ℕ)
  have hx : 0<x := div_pos (by exact_mod_cast (show 0<k by omega))
    (by exact_mod_cast (show 0<N-k by omega))
  have hx1 : x≤1 := by
    apply (div_le_one (by exact_mod_cast (show 0<N-k by omega) : (0:ℝ)<(N-k:ℕ))).mpr
    exact_mod_cast (show k≤N-k by omega)
  have ha : 0≤weightedLabelSum I R s := by unfold weightedLabelSum;positivity
  have hmean := binomialWeight_mean_sqrt_lower N k hk hN
  change (1+x)^N≤Real.exp 3*Real.sqrt ((k:ℝ)+1)*((N.choose k:ℝ)*x^k) at hmean
  have hb := label_generating_sharp (weightedLabelSum I R s)
    (Real.exp 3*Real.sqrt ((k:ℝ)+1)*(N.choose k:ℝ)) x I R N k s ha hx hx1 hs hIR hR
    (weightedLabelSum_generating I R s x hx.le hx1) (by convert hmean using 1; ring)
  have hch : (0:ℝ)<N.choose k := by exact_mod_cast Nat.choose_pos (by omega : k≤N)
  apply (div_le_iff₀ hch).mpr
  convert hb using 1; ring

lemma label_entropy_sharp_damping (C:ℝ) (hC:0≤C) (N k s:ℕ) (hk:1≤k)
    (hN:2*k≤N) (_hs:s≤k) :
    let x := (k:ℝ)/(N-k:ℕ)
    C*Real.sqrt ((k:ℝ)+1)*x^(k-s)*(1+x)^(-(N:ℝ)/6)≤
      C*Real.sqrt ((k:ℝ)+1)*Real.exp (-(k:ℝ)/6) := by
  dsimp only
  let x := (k:ℝ)/(N-k:ℕ)
  have hx : 0<x := div_pos (by exact_mod_cast (show 0<k by omega))
    (by exact_mod_cast (show 0<N-k by omega))
  have hx1 : x≤1 := by
    apply (div_le_one (by exact_mod_cast (show 0<N-k by omega) : (0:ℝ)<(N-k:ℕ))).mpr
    exact_mod_cast (show k≤N-k by omega)
  have hpow : x^(k-s)≤1 := pow_le_one₀ hx.le hx1
  have hr : (1+x)^(-(N:ℝ)/6)≤Real.exp (-(k:ℝ)/6) := by
    rw [Real.rpow_def_of_pos (by linarith : 0<1+x)]
    apply Real.exp_le_exp.mpr
    have he := binomial_mean_log N k hk hN
    change (k:ℝ)≤N*Real.log (1+x) at he
    nlinarith
  calc
    _≤C*Real.sqrt ((k:ℝ)+1)*(1+x)^(-(N:ℝ)/6) := by
      have hp : 0≤C*Real.sqrt ((k:ℝ)+1) := mul_nonneg hC (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hpow) (Real.rpow_nonneg (by linarith) _)
    _≤_ := mul_le_mul_of_nonneg_left hr (by positivity)

end WP.V5.FoundationsLabelEntropyProof
