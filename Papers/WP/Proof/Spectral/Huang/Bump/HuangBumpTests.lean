import Papers.WP.Proof.Spectral.Huang.Bump.ConvolutionTools
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialObjects

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CriticalCountProof
open MeasureTheory Set Function

lemma bump_convolution_continuous (b : HuangBump) : Continuous (huangBumpConvolution b) :=
  realConvolution_continuous b.smooth.continuous b.smooth.continuous b.compact_support

lemma bump_convolution_compact (b : HuangBump) : HasCompactSupport (huangBumpConvolution b) :=
  realConvolution_compact b.compact_support b.compact_support

lemma bump_convolution_nonneg (b : HuangBump) : ∀ x, 0 ≤ huangBumpConvolution b x :=
  realConvolution_nonneg b.nonneg b.nonneg

lemma bump_convolution_even (b : HuangBump) : Function.Even (huangBumpConvolution b) :=
  realConvolution_even b.even b.even

lemma bump_convolution_integral_one (b : HuangBump) :
    (∫ u, huangBumpConvolution b u) = 1 := by
  have hi : Integrable b.toFun :=
    b.smooth.continuous.integrable_of_hasCompactSupport b.compact_support
  change (∫ u, realConvolution b.toFun b.toFun u) = 1
  rw [realConvolution_integral hi hi,b.integral_one,one_mul]

lemma bump_multiplier_gt_one (b : HuangBump) : 1 < huangMultiplierA b := by
  let h : ℝ → ℝ := huangBumpConvolution b
  have hc : Continuous h := bump_convolution_continuous b
  have hcs : HasCompactSupport h := bump_convolution_compact b
  have hn : ∀ x, 0 ≤ h x := bump_convolution_nonneg b
  have hi : Integrable h := hc.integrable_of_hasCompactSupport hcs
  have hi1 : (∫ x, h x) = 1 := bump_convolution_integral_one b
  have hpc : Continuous (fun x => h x * Real.cosh (x/2)) :=
    hc.mul (Real.continuous_cosh.comp (continuous_id.div_const 2))
  have hpi : Integrable (fun x => h x * Real.cosh (x/2)) :=
    hpc.integrable_of_hasCompactSupport hcs.mul_right
  have hle : ∀ x, h x ≤ h x * Real.cosh (x/2) :=
    fun x => le_mul_of_one_le_right (hn x) (Real.one_le_cosh _)
  change 1 < ∫ x, h x * Real.cosh (x/2)
  by_contra ha
  have hupper : (∫ x, h x * Real.cosh (x/2)) ≤ 1 := le_of_not_gt ha
  have hEq : (∫ x, h x) = ∫ x, h x * Real.cosh (x/2) := by
    rw [hi1]
    exact le_antisymm (by rw [←hi1]; exact integral_mono hi hpi hle) hupper
  have hae := (integral_eq_iff_of_ae_le hi hpi (ae_of_all _ hle)).mp hEq
  have hz : h =ᵐ[volume] 0 := by
    filter_upwards [hae, volume.ae_ne (0:ℝ)] with x he hx
    change h x = 0
    change h x = h x * Real.cosh (x/2) at he
    have hs : 0 < Real.cosh (x/2)-1 :=
      sub_pos.mpr (Real.one_lt_cosh.mpr (div_ne_zero hx (by norm_num)))
    have hm : h x * (Real.cosh (x/2)-1) = 0 := by nlinarith [he]
    exact (mul_eq_zero.mp hm).resolve_right hs.ne'
  have hi0 : (∫ x, h x) = 0 := integral_eq_zero_of_ae hz
  linarith

lemma positive_convolution_power_properties (h : ℝ → ℝ) (L B : ℝ)
    (hc : Continuous h) (hcs : HasCompactSupport h) (he : Function.Even h)
    (hn : ∀ x, 0 ≤ h x) (hi : (∫ x, h x) = 1) (hB : 0 ≤ B)
    (hb : ∀ x, |h x| ≤ B) (hs : ∀ x, L < |x| → h x = 0) :
    ∀ n : ℕ,
      Continuous (huangPositiveConvolutionPower h n) ∧
      HasCompactSupport (huangPositiveConvolutionPower h n) ∧
      Function.Even (huangPositiveConvolutionPower h n) ∧
      (∀ x, |huangPositiveConvolutionPower h n x| ≤ B) ∧
      ∀ x, ((n+1:ℕ):ℝ)*L < |x| → huangPositiveConvolutionPower h n x = 0 := by
  intro n
  induction n with
  | zero =>
    refine ⟨hc,hcs,he,hb,?_⟩
    simpa only [Nat.zero_add,Nat.cast_one,one_mul,huangPositiveConvolutionPower] using hs
  | succ n ih =>
    obtain ⟨hpc,hpcs,hpe,hpb,hps⟩ := ih
    refine ⟨realConvolution_continuous hc hpc hpcs,
      realConvolution_compact hcs hpcs,realConvolution_even he hpe,
      realConvolution_bound hc hpc hcs hpcs hn hi hB hpb,?_⟩
    intro x hx
    have hx' : L+((n+1:ℕ):ℝ)*L < |x| := by push_cast at hx ⊢; nlinarith
    exact realConvolution_radius hs hps x hx'

theorem actual_bump_tests (b : HuangBump) :
    ∃ L B : ℝ, 1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B := by
  let h : ℝ → ℝ := huangBumpConvolution b
  have hc : Continuous h := bump_convolution_continuous b
  have hcs : HasCompactSupport h := bump_convolution_compact b
  obtain ⟨R,hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0:ℝ)
  obtain ⟨B0,hB0⟩ := hcs.exists_bound_of_continuous hc
  let L : ℝ := max 1 R
  let B : ℝ := max B0 0
  have hL : 1 ≤ L := le_max_left _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hb : ∀ x, |h x| ≤ B := by
    intro x
    have ht : |h x| ≤ B0 := by simpa only [Real.norm_eq_abs] using hB0 x
    exact ht.trans (le_max_left _ _)
  have hs : ∀ x, L < |x| → h x = 0 := by
    intro x hx
    by_contra hn
    have hts : x ∈ tsupport h := subset_closure (show x ∈ Function.support h from hn)
    have hr : |x| ≤ R := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hR hts
    have hRL : R ≤ L := le_max_right _ _
    linarith
  have hall := positive_convolution_power_properties h L B hc hcs (bump_convolution_even b)
    (bump_convolution_nonneg b) (bump_convolution_integral_one b) hB hb hs
  refine ⟨L,B,hL,hB,bump_multiplier_gt_one b,?_⟩
  intro j hj
  have hj0 : j ≠ 0 := by omega
  have hindex : j-1+1 = j := by omega
  obtain ⟨hpc,_hpcs,hpe,hpb,hps⟩ := hall (j-1)
  simp only [huangConvolutionTest,ite_eq_right hj0]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (by linarith),hB,hpc.measurable,hpe,hpb,?_⟩
  simpa only [hindex] using hps

end WP.V5.Spectral.CriticalCountProof
