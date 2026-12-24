import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Counting

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Spectral.FunnelWordTail WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge Real

/-- The actual primitive length bound inherits the true cyclic block count. -/
theorem actual_primitive_length_ge_waist (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) :
    s.val ≤ Classes.length (actualFunnelGroup s) a := by
  have hp:=primitive_sigma_code_spec s a
  have hw:=actual_word_length_ge_blocks s.val s.property (primitiveSigmaCode s a).1 hp.1
    (primitiveSigmaCode s a).2.1 (primitiveSigmaCode s a).2.2 hp.2.1 hp.2.2
  rw [←primitive_sigma_code_length s a] at hw
  have hq:(1:ℝ) ≤ ((primitiveSigmaCode s a).1:ℝ) := by exact_mod_cast hp.1
  have hs:s.val ≤ ((primitiveSigmaCode s a).1:ℝ)*s.val := by nlinarith [s.property]
  exact hs.trans hw

/-- A concrete scalar threshold, depending only on the real exponent. -/
def tailThreshold (z:ℝ) : ℝ := max 1 (((integerPowerMass z)^2+log 2)/z)

lemma tail_threshold_positive (z:ℝ) : 0 < tailThreshold z :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

lemma word_ratio_le_half {z:ℝ} (hz:1/2  <  z) (s:ℝ) (hs:tailThreshold z ≤ s) :
    wordRatio z s ≤ 1/2 := by
  have hz0:0 < z := by linarith
  have hdiv:((integerPowerMass z)^2+log 2)/z ≤ s :=
    (le_max_right _ _).trans hs
  have hprod := (div_le_iff₀ hz0).mp hdiv
  have he:(integerPowerMass z)^2-z*s ≤ -log 2 := by nlinarith
  calc
    wordRatio z s=(integerPowerMass z)^2*exp (-z*s) := rfl
    _  ≤  exp ((integerPowerMass z)^2)*exp (-z*s) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((integerPowerMass z)^2)]) (exp_pos _).le
    _ = exp ((integerPowerMass z)^2-z*s) := by rw [←exp_add];congr 1;ring
    _  ≤  exp (-log 2) := exp_le_exp.mpr he
    _ = 1/2 := by rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2)];norm_num

/-- TRUE actual primitive exponential tail, UNIFORM on every sufficiently
large positive physical waist. All classes are original deck classes and
all codes/signs were retained in the genuine injection. No source-specific
summability, error or class-count result is supplied as an input. -/
theorem actual_primitive_uniform_exponential_tail (z:ℝ) (hz:1/2  <  z) :
    ∃S C:ℝ,0 < S ∧ 0 < C ∧ ∀s:Waist,S ≤ s.val →
      Summable (fun a:Classes.Primitive (actualFunnelGroup s)=>exp (-z*Classes.length (actualFunnelGroup s) a)) ∧
      (∑'a:Classes.Primitive (actualFunnelGroup s),exp (-z*Classes.length (actualFunnelGroup s) a)) ≤ C*exp (-z*s.val) := by
  let S:=tailThreshold z
  let C:=2*((integerPowerMass z)^2+1)
  have hC:0 < C := by dsimp [C];nlinarith [sq_nonneg (integerPowerMass z)]
  refine ⟨S,C,tail_threshold_positive z,hC,?_⟩
  intro s hs
  have hr:=word_ratio_le_half hz s.val hs
  have hr0:0 ≤ wordRatio z s.val := mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hr1:wordRatio z s.val < 1 := by linarith
  have hm:=actual_primitive_exponential_mass hz s hr1
  refine ⟨hm.1,hm.2.trans ?_⟩
  have hden:0 < 1-wordRatio z s.val := by linarith
  have hprod:=mul_nonneg hr0 (show 0 ≤ 1-2*wordRatio z s.val by linarith)
  calc
    wordRatio z s.val/(1-wordRatio z s.val) ≤ 2*wordRatio z s.val := by
      apply (div_le_iff₀ hden).mpr
      nlinarith
    _  ≤  C*exp (-z*s.val) := by
      dsimp [C,wordRatio]
      nlinarith [exp_pos (-z*s.val)]

end WP.V5.Spectral.PrimitiveBlocks
