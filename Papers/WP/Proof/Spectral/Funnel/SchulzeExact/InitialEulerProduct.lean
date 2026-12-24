import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.OrbitalSum
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PrimitiveExponentialMass
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.DoubleSeries
import Papers.WP.Proof.Spectral.Funnel.WaistLogarithmic.Series
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn

/-! The original squared Euler product at each nonnegative waist, on the
full domain of its genuine absolutely convergent product. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.SchulzeExact
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral ModelZeta Set Filter Complex
open scoped NNReal UpperHalfPlane Topology

private abbrev EulerIndex (s : ℝ≥0) := Classes.Primitive (sourceGroup s) × ℕ

private def baseFactor (s : ℝ≥0) (p : EulerIndex s) (z : ℂ) : ℂ :=
  waistBaseFactor (Classes.length (sourceGroup s) p.1) p.2 z

private def baseProduct (s : ℝ≥0) (z : ℂ) : ℂ := ∏' p : EulerIndex s, baseFactor s p z

private lemma pair_majorant_summable (s : ℝ≥0) (a l : ℝ) (ha : 1 < a) (hl : 0 < l) :
    Summable (fun p : EulerIndex s =>
      Real.exp (-a * Classes.length (sourceGroup s) p.1) * Real.exp (-l) ^ p.2) := by
  obtain ⟨U,_,hs,M,_,hMass⟩ := source_primitive_exponential_mass s a ha
  have h1 := (hMass s hs).1
  have h2 := summable_geometric_of_lt_one (Real.exp_pos (-l)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  apply (summable_prod_of_nonneg (fun _ => by positivity)).2
  refine ⟨fun p => h2.mul_left (Real.exp (-a * Classes.length (sourceGroup s) p)), ?_⟩
  simp_rw [tsum_mul_left]
  exact h1.mul_right _

private lemma pair_exponential_bound (s : ℝ≥0) (a l : ℝ) (p : EulerIndex s) (z : ℂ)
    (hl : l ≤ Classes.length (sourceGroup s) p.1) (hz : a ≤ z.re) :
    ‖Complex.exp (-((z + (p.2 : ℂ)) * (Classes.length (sourceGroup s) p.1 : ℂ)))‖ ≤
      Real.exp (-a * Classes.length (sourceGroup s) p.1) * Real.exp (-l) ^ p.2 := by
  rw [waist_exponential_norm, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp := Classes.length_pos (sourceGroup s) p.1
  have hj : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  nlinarith only [mul_nonneg (sub_nonneg.mpr hz) hp.le, mul_nonneg hj (sub_nonneg.mpr hl)]

private lemma base_locally_uniform (s : ℝ≥0) (a : ℝ) (ha : 1 < a) :
    MultipliableLocallyUniformlyOn (baseFactor s) (rightHalfPlane a) := by
  obtain ⟨l,hl,hLower⟩ := source_primitive_systole_pos s
  have h := Summable.multipliableLocallyUniformlyOn_one_add
    (f := fun p : EulerIndex s => fun z : ℂ =>
      -Complex.exp (-((z + (p.2 : ℂ)) * (Classes.length (sourceGroup s) p.1 : ℂ))))
    (K := rightHalfPlane a) (rightHalfPlane_isOpen a) (pair_majorant_summable s a l ha hl)
    (Eventually.of_forall fun p z hz => by
      rw [norm_neg]
      exact pair_exponential_bound s a l p z (hLower p.1) (le_of_lt hz))
    (fun _ => by fun_prop)
  change MultipliableLocallyUniformlyOn (fun p : EulerIndex s => fun z : ℂ =>
    1 - Complex.exp (-((z + (p.2 : ℂ)) * (Classes.length (sourceGroup s) p.1 : ℂ))))
    (rightHalfPlane a)
  simpa only [sub_eq_add_neg] using h

private lemma base_multipliable (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    Multipliable (fun p : EulerIndex s => baseFactor s p z) := by
  exact (base_locally_uniform s ((1 + z.re) / 2) (by linarith)).multipliable (by
    change (1 + z.re) / 2 < z.re
    linarith)

private lemma base_factor_ne_zero (s : ℝ≥0) (p : EulerIndex s) (z : ℂ) (hz : 0 < z.re) :
    baseFactor s p z ≠ 0 :=
  waist_base_factor_ne_zero _ (Classes.length_pos _ p.1) _ z hz

private lemma base_ne_zero (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) : baseProduct s z ≠ 0 := by
  obtain ⟨l,hl,hLower⟩ := source_primitive_systole_pos s
  unfold baseProduct
  apply tprod_one_add_ne_zero_of_summable
    (f := fun p : EulerIndex s => -Complex.exp
      (-((z + (p.2 : ℂ)) * (Classes.length (sourceGroup s) p.1 : ℂ))))
  · intro p
    simpa only [baseFactor, waistBaseFactor, ← sub_eq_add_neg] using base_factor_ne_zero s p z (by linarith)
  · apply (pair_majorant_summable s z.re l hz hl).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    rw [norm_neg]
    exact pair_exponential_bound s z.re l p z (hLower p.1) le_rfl

private lemma actual_euler_eq_base_square (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    actualEulerProduct s z = baseProduct s z ^ 2 := by
  have hm := base_multipliable s z hz
  have hs := (hm.pow 2).tprod_prod'
    (fun p => (waist_base_multipliable (Classes.length (sourceGroup s) p)
      (Classes.length_pos _ p) z (show z ∈ rightHalfPlane 0 from by change 0 < z.re; linarith)).pow 2)
  change (∏' p : EulerIndex s, baseFactor s p z ^ 2) = actualEulerProduct s z at hs
  rw [← hs]
  exact hm.tprod_pow 2

private lemma base_differentiableOn (s : ℝ≥0) (a : ℝ) (ha : 1 < a) :
    DifferentiableOn ℂ (baseProduct s) (rightHalfPlane a) := by
  apply (base_locally_uniform s a ha).hasProdLocallyUniformlyOn.differentiableOn
    ?_ (rightHalfPlane_isOpen a)
  exact Eventually.of_forall fun t => by
    simpa only [Finset.prod_fn] using
      DifferentiableOn.finsetProd (s := rightHalfPlane a)
        (fun p _ => by unfold baseFactor waistBaseFactor; fun_prop)

theorem actual_euler_ne_zero (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    actualEulerProduct s z ≠ 0 := by
  rw [actual_euler_eq_base_square s z hz]
  exact pow_ne_zero 2 (base_ne_zero s z hz)

/-- The literal Euler product is holomorphic on its absolute convergence
domain, including for the original zero-waist surface. -/
theorem actual_euler_analytic (s : ℝ≥0) :
    AnalyticOnNhd ℂ (actualEulerProduct s) (rightHalfPlane 1) := by
  have hDiff : DifferentiableOn ℂ (baseProduct s) (rightHalfPlane 1) := by
    intro z hz
    let a := (1 + z.re) / 2
    have ha : 1 < a := by change 1 < z.re at hz; dsimp [a]; linarith
    have haz : z ∈ rightHalfPlane a := by change 1 < z.re at hz; change a < z.re; dsimp [a]; linarith
    exact ((base_differentiableOn s a ha).differentiableAt
      ((rightHalfPlane_isOpen a).mem_nhds haz)).differentiableWithinAt
  apply AnalyticOnNhd.congr (rightHalfPlane_isOpen 1)
    ((hDiff.pow 2).analyticOnNhd (rightHalfPlane_isOpen 1))
  intro z hz
  exact (actual_euler_eq_base_square s z hz).symm

/-- The normalization at two is nonzero on the whole actual family. -/
theorem actual_euler_normalized_anchor_ne_zero (s : ℝ≥0) :
    actualEulerProduct s 2 / sourceEdgeFactor s 2 ≠ 0 := by
  apply div_ne_zero (actual_euler_ne_zero s 2 (by norm_num))
  by_cases h : s = 0
  · simp [sourceEdgeFactor,h]
  · rw [sourceEdgeFactor,ite_eq_right h]
    exact waist_factor_ne_zero (s : ℝ)
      (lt_of_le_of_ne s.property (fun he => h (Subtype.ext he.symm))) 2 (by
        change 0 < (2 : ℂ).re
        norm_num)

section OrientedEuler

open WP.Geometry.ActualOrientedPrimitive

local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

private abbrev OrientedIndex (s : ℝ≥0) := Primitive (sourceGroup s) × ℕ

private def duplicatedFactor (s : ℝ≥0) (z : ℂ) (p : EulerIndex s × Bool) : ℂ :=
  baseFactor s p.1 z

private lemma duplicated_multipliable (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    Multipliable (duplicatedFactor s z) := by
  obtain ⟨l,hl,hLower⟩ := source_primitive_systole_pos s
  let f (p : EulerIndex s) :=
    -Complex.exp (-((z + (p.2 : ℂ)) * (Classes.length (sourceGroup s) p.1 : ℂ)))
  have hNorm : Summable (fun p => ‖f p‖) := by
    apply (pair_majorant_summable s z.re l hz hl).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    rw [show ‖f p‖ = ‖Complex.exp (-((z + (p.2 : ℂ)) *
      (Classes.length (sourceGroup s) p.1 : ℂ)))‖ by simp only [f,norm_neg]]
    exact pair_exponential_bound s z.re l p z (hLower p.1) le_rfl
  have hDup : Summable (fun p : EulerIndex s × Bool => ‖f p.1‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun p => (hasSum_fintype (fun _ : Bool => ‖f p‖)).summable,?_⟩
    simp only [tsum_fintype,Fintype.sum_bool]
    exact hNorm.add hNorm
  change Multipliable (fun p : EulerIndex s × Bool => 1 + f p.1)
  exact multipliable_one_add_of_summable hDup

private def orientedFactor (s : ℝ≥0) (z : ℂ) (p : OrientedIndex s) : ℂ :=
  waistBaseFactor (length (sourceGroup s) p.1) p.2 z

private lemma duplicated_factor_eq (s : ℝ≥0) (z : ℂ) (p : EulerIndex s × Bool) :
    orientedFactor s z (repetitionEquiv (sourceGroup s) p) = duplicatedFactor s z p := by
  have h := forget_repetitionEquiv (sourceGroup s) p
  exact congrArg (fun q : EulerIndex s => baseFactor s q z) h

private lemma oriented_multipliable (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    Multipliable (orientedFactor s z) := by
  rw [← (repetitionEquiv (sourceGroup s)).multipliable_iff]
  simpa only [Function.comp_def,duplicated_factor_eq] using duplicated_multipliable s z hz

/-- The original unoriented squared Euler product is precisely the product
over both genuine oriented primitive classes, with no artificial factor. -/
theorem actual_euler_eq_oriented_product (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    actualEulerProduct s z = ∏' c : Primitive (sourceGroup s),
      waistBaseProduct (length (sourceGroup s) c) z := by
  have hSquare := ((base_multipliable s z hz).pow 2).tprod_prod'
    (fun p => (waist_base_multipliable (Classes.length (sourceGroup s) p)
      (Classes.length_pos _ p) z (show z ∈ rightHalfPlane 0 from by change 0 < z.re; linarith)).pow 2)
  change (∏' p : EulerIndex s, baseFactor s p z ^ 2) = actualEulerProduct s z at hSquare
  have hDup := (duplicated_multipliable s z hz).tprod_prod'
    (fun _ => (hasProd_fintype _).multipliable)
  simp only [duplicatedFactor,tprod_fintype,Fintype.prod_bool,← pow_two] at hDup
  have hOriented := (oriented_multipliable s z hz).tprod_prod' (fun c =>
    waist_base_multipliable (length (sourceGroup s) c) (length_pos _ c) z (lt_trans zero_lt_one hz))
  calc
    _ = ∏' p : EulerIndex s, baseFactor s p z ^ 2 := hSquare.symm
    _ = ∏' p : EulerIndex s × Bool, duplicatedFactor s z p := hDup.symm
    _ = ∏' p : OrientedIndex s, orientedFactor s z p := by
      simpa only [duplicated_factor_eq] using
        (repetitionEquiv (sourceGroup s)).tprod_eq (orientedFactor s z)
    _ = _ := hOriented

end OrientedEuler

private theorem summable_source_length_exp (s : ℝ≥0) (a : ℝ) (ha : 1 < a) :
    Summable (fun p : Classes.Primitive (sourceGroup s) =>
      Classes.length (sourceGroup s) p * Real.exp (-a * Classes.length (sourceGroup s) p)) := by
  let b := (1 + a) / 2
  let d := a - b
  have hb : 1 < b := by dsimp only [b]; linarith
  have hd : 0 < d := by dsimp only [d,b]; linarith
  obtain ⟨U,_,hs,M,_,hMass⟩ := source_primitive_exponential_mass s b hb
  apply ((hMass s hs).1.div_const d).of_nonneg_of_le
    (fun p => mul_nonneg (Classes.length_pos (sourceGroup s) p).le (Real.exp_pos _).le)
  intro p
  let l := Classes.length (sourceGroup s) p
  have hE : d * l ≤ Real.exp (d * l) := by linarith only [Real.add_one_le_exp (d * l)]
  change l * Real.exp (-a * l) ≤ Real.exp (-b * l) / d
  apply (le_div_iff₀ hd).mpr
  calc
    _ = (d * l) * Real.exp (-a * l) := by ring
    _ ≤ Real.exp (d * l) * Real.exp (-a * l) := mul_le_mul_of_nonneg_right hE (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp only [d]; ring

private theorem summable_source_base_logDeriv (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    Summable (fun p : EulerIndex s => logDeriv (baseFactor s p) z) := by
  obtain ⟨l,hl,hLower⟩ := source_primitive_systole_pos s
  let d := 1 - Real.exp (-z.re * l)
  have hd : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  let w (p : Classes.Primitive (sourceGroup s)) :=
    Classes.length (sourceGroup s) p * Real.exp (-z.re * Classes.length (sourceGroup s) p) / d
  have hw : Summable w := (summable_source_length_exp s z.re hz).div_const d
  have hGeo := summable_geometric_of_lt_one (Real.exp_pos (-l)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  have hWn (p : Classes.Primitive (sourceGroup s)) : 0 ≤ w p :=
    div_nonneg (mul_nonneg (Classes.length_pos (sourceGroup s) p).le (Real.exp_pos _).le) hd.le
  have hm : Summable (fun p : EulerIndex s => w p.1 * Real.exp (-l) ^ p.2) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (hWn p.1) (by positivity))).2
    refine ⟨fun p => hGeo.mul_left (w p),?_⟩
    simp_rw [tsum_mul_left]
    exact hw.mul_right _
  apply hm.of_norm_bounded
  intro p
  let x := Classes.length (sourceGroup s) p.1
  have hx := Classes.length_pos (sourceGroup s) p.1
  have hden : d ≤ ‖waistBaseFactor x p.2 z‖ := by
    apply le_trans _ (waist_factor_denominator_lower x hx p.2 z)
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hLower p.1)
      (neg_nonpos.mpr (zero_lt_one.trans hz).le))
  change ‖logDeriv (waistBaseFactor x p.2) z‖ ≤ w p.1 * Real.exp (-l) ^ p.2
  rw [waist_base_factor_logDeriv,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  calc
    _ ≤ (x * (Real.exp (-z.re * x) * Real.exp (-l) ^ p.2)) / ‖waistBaseFactor x p.2 z‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pair_exponential_bound s z.re l p z (hLower p.1) le_rfl) hx.le) (norm_nonneg _)
    _ ≤ (x * (Real.exp (-z.re * x) * Real.exp (-l) ^ p.2)) / d :=
      div_le_div_of_nonneg_left (by positivity) hd hden
    _ = _ := by dsimp only [w,x]; ring

/-- The absolute right-half-plane logarithmic derivative of every original
Euler product, including the exact zero-waist endpoint. -/
theorem actual_initial_euler_logDeriv_eq_primitive_sum (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    logDeriv (actualEulerProduct s) z = 2 * ∑' p : Classes.Primitive (sourceGroup s) × ℕ,
      logDeriv (waistBaseFactor (Classes.length (sourceGroup s) p.1) p.2) z := by
  let a := (1 + z.re) / 2
  have ha : 1 < a := by dsimp only [a]; linarith
  have haz : z ∈ rightHalfPlane a := by change (1 + z.re) / 2 < z.re; linarith
  have hLog : logDeriv (baseProduct s) z = ∑' p : EulerIndex s, logDeriv (baseFactor s p) z :=
    logDeriv_tprod_eq_tsum (rightHalfPlane_isOpen a) haz
      (fun p => base_factor_ne_zero s p z (by linarith))
      (fun p => by unfold baseFactor waistBaseFactor; fun_prop)
      (summable_source_base_logDeriv s z hz) (base_locally_uniform s a ha) (base_ne_zero s z hz)
  have he : actualEulerProduct s =ᶠ[nhds z] fun w => baseProduct s w ^ 2 := by
    filter_upwards [(rightHalfPlane_isOpen 1).mem_nhds hz] with w hw
    exact actual_euler_eq_base_square s w hw
  have hd := ((base_differentiableOn s a ha) z haz).differentiableAt
    ((rightHalfPlane_isOpen a).mem_nhds haz)
  rw [(logDeriv_congr_nhds he).self_of_nhds,logDeriv_fun_pow hd,hLog]
  norm_num only [Nat.cast_ofNat]
  rfl

/-- One positive repetition of an original unoriented primitive class,
before orienting the total Euler sum. -/
def initialPrimitiveRepetitionTerm (s : ℝ≥0) (z : ℂ)
    (p : Classes.Primitive (sourceGroup s) × ℕ) : ℂ :=
  let L := Classes.length (sourceGroup s) p.1
  (L : ℂ) * Complex.exp (-z * ((p.2 + 1 : ℕ) : ℂ) * (L : ℂ)) /
    (1 - Complex.exp (-(((p.2 + 1 : ℕ) : ℂ) * (L : ℂ))))

private theorem initial_repetition_absolute (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    Summable (fun p : EulerIndex s => ‖initialPrimitiveRepetitionTerm s z p‖) := by
  obtain ⟨𝓁,h𝓁,hLower⟩ := source_primitive_systole_pos s
  let d := 1 - Real.exp (-𝓁)
  let M (p : Classes.Primitive (sourceGroup s)) :=
    Classes.length (sourceGroup s) p * Real.exp (-z.re * Classes.length (sourceGroup s) p) / d
  have hD : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h𝓁))
  have hM : Summable M := (summable_source_length_exp s z.re hz).div_const d
  have hC : 0 < z.re * 𝓁 := mul_pos (zero_lt_one.trans hz) h𝓁
  have hGeo := summable_geometric_of_lt_one (Real.exp_pos (-(z.re * 𝓁))).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hC))
  have hMO (p : Classes.Primitive (sourceGroup s)) : 0 ≤ M p :=
    div_nonneg (mul_nonneg (Classes.length_pos (sourceGroup s) p).le (Real.exp_pos _).le) hD.le
  have hBoundSeries : Summable (fun p : EulerIndex s =>
      M p.1 * Real.exp (-(z.re * 𝓁)) ^ p.2) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (hMO p.1) (by positivity))).2
    refine ⟨fun p => hGeo.mul_left (M p),?_⟩
    simp_rw [tsum_mul_left]
    exact hM.mul_right _
  apply hBoundSeries.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro p
  let x := Classes.length (sourceGroup s) p.1
  let j := p.2
  have hx := Classes.length_pos (sourceGroup s) p.1
  have hX : 𝓁 ≤ x := hLower p.1
  have hE : Real.exp (-z.re * ((j+1 : ℕ) : ℝ) * x) ≤
      Real.exp (-z.re*x) * Real.exp (-(z.re*𝓁))^j := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have hN : 0 ≤ (j : ℝ) * z.re * (x-𝓁) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (zero_lt_one.trans hz).le) (sub_nonneg.mpr hX)
    nlinarith only [hN]
  have hDen : d ≤ 1-Real.exp (-((j+1 : ℕ) : ℝ)*x) := by
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [hX,mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hx.le]
  rw [initialPrimitiveRepetitionTerm,WaistLog.source_term_norm x hx z j]
  calc
    _ ≤ (x * (Real.exp (-z.re*x) * Real.exp (-(z.re*𝓁))^j)) /
        (1-Real.exp (-((j+1 : ℕ) : ℝ)*x)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE hx.le) (hD.le.trans hDen)
    _ ≤ (x * (Real.exp (-z.re*x) * Real.exp (-(z.re*𝓁))^j)) / d :=
      div_le_div_of_nonneg_left (by positivity) hD hDen
    _ = _ := by dsimp [M,x,j]; ring

/-- For every original slice, including the literal zero-waist group,
the initial logarithmic derivative is the sum of all genuine positive
primitive repetitions with the original oriented multiplicity. -/
theorem actual_initial_euler_logDeriv_eq_repetitions (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    logDeriv (actualEulerProduct s) z = 2 * ∑' p : EulerIndex s, initialPrimitiveRepetitionTerm s z p := by
  have hD := summable_source_base_logDeriv s z hz
  have hR := (initial_repetition_absolute s z hz).of_norm
  rw [actual_initial_euler_logDeriv_eq_primitive_sum s z hz]
  apply congrArg (fun v : ℂ => 2*v)
  change ∑' p : EulerIndex s, logDeriv (baseFactor s p) z = _
  rw [hD.tsum_prod,hR.tsum_prod]
  apply tsum_congr
  intro p
  let x := Classes.length (sourceGroup s) p
  have hx : 0 < x := Classes.length_pos (sourceGroup s) p
  have hz0 : z ∈ rightHalfPlane 0 := zero_lt_one.trans hz
  have hL : 2 * (∑' j : ℕ, logDeriv (baseFactor s (p,j)) z) =
      logDeriv (waistFactor x) z := by
    rw [waist_logDeriv_eq_tsum x hx z hz0]
    congr 1
    exact tsum_congr (fun j => waist_base_factor_logDeriv x j z)
  have hE : logDeriv (waistFactor x) z =
      2 * (∑' j : ℕ, initialPrimitiveRepetitionTerm s z (p,j)) := by
    rw [waist_logDeriv_eq_source_series x hx z hz0]
    rfl
  exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (hL.trans hE)


section OrientedLogarithmicDerivative

open WP.Geometry.ActualOrientedPrimitive

local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The literal oriented repetition series is absolutely convergent
on the initial half-plane, including the pinched original endpoint. -/
theorem actual_initial_oriented_repetition_absolute (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    Summable (fun p : Primitive (sourceGroup s) × ℕ =>
      ‖initialPrimitiveRepetitionTerm s z (forget (sourceGroup s) p.1,p.2)‖) := by
  let f (p : EulerIndex s) := 2 * initialPrimitiveRepetitionTerm s z p
  have hF : Summable (fun p : EulerIndex s => ‖f p‖) := by
    simpa only [f,norm_mul,norm_ofNat] using (initial_repetition_absolute s z hz).mul_left 2
  have hTerm (p : Primitive (sourceGroup s) × ℕ) :
      f (forget (sourceGroup s) p.1,p.2) / 2 =
        initialPrimitiveRepetitionTerm s z (forget (sourceGroup s) p.1,p.2) := by
    dsimp only [f]
    ring
  simpa only [hTerm] using summable_half_forget (sourceGroup s) f hF

/-- The two genuine orientations account for the entire initial Euler
logarithmic derivative with the literal deck primitive classes. -/
theorem actual_initial_euler_logDeriv_eq_oriented_repetitions
    (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    logDeriv (actualEulerProduct s) z =
      ∑' p : Primitive (sourceGroup s) × ℕ,
        initialPrimitiveRepetitionTerm s z (forget (sourceGroup s) p.1,p.2) := by
  let f (p : EulerIndex s) := 2 * initialPrimitiveRepetitionTerm s z p
  have hF : Summable (fun p : EulerIndex s => ‖f p‖) := by
    simpa only [f,norm_mul,norm_ofNat] using (initial_repetition_absolute s z hz).mul_left 2
  have h := tsum_half_forget_eq (sourceGroup s) f hF
  rw [actual_initial_euler_logDeriv_eq_repetitions s z hz,← tsum_mul_left]
  change (∑' p, f p) = _
  rw [← h]
  exact tsum_congr (fun p => by dsimp only [f]; ring)

/-- On the initial half-plane the actual normalized derivative is the
genuine oriented primitive sum minus the prescribed short factor. -/
theorem actual_initial_normalized_logDeriv_eq_oriented_repetitions
    (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    logDeriv (fun w => actualEulerProduct s w / sourceEdgeFactor s w) z =
      (∑' p : Primitive (sourceGroup s) × ℕ,
        initialPrimitiveRepetitionTerm s z (forget (sourceGroup s) p.1,p.2)) -
        logDeriv (sourceEdgeFactor s) z := by
  have hA := (actual_euler_analytic s z hz).differentiableAt
  have hEdge : DifferentiableAt ℂ (sourceEdgeFactor s) z ∧ sourceEdgeFactor s z ≠ 0 := by
    by_cases hs : s = 0
    · have he : sourceEdgeFactor s = fun _ => (1 : ℂ) := by
        funext w
        simp [sourceEdgeFactor,hs]
      rw [he]
      exact ⟨differentiableAt_const _,one_ne_zero⟩
    · have hPos : 0 < (s : ℝ) :=
        lt_of_le_of_ne s.property (fun h => hs (Subtype.ext h.symm))
      have h0 : z ∈ rightHalfPlane 0 := zero_lt_one.trans hz
      have he : sourceEdgeFactor s = waistFactor (s : ℝ) := by
        funext w
        simp [sourceEdgeFactor,hs]
      rw [he]
      exact ⟨((waist_factor_differentiableOn _ hPos) z h0).differentiableAt
        ((rightHalfPlane_isOpen 0).mem_nhds h0),waist_factor_ne_zero _ hPos z h0⟩
  rw [logDeriv_fun_div z (actual_euler_ne_zero s z hz) hEdge.2 hA hEdge.1,
    actual_initial_euler_logDeriv_eq_oriented_repetitions s z hz]

end OrientedLogarithmicDerivative

end WP.V5.Spectral.SchulzeExact
