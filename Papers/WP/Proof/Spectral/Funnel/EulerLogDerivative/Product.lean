import Papers.WP.Proof.Spectral.Funnel.CompactAnalytic.ComplexOriented
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.DoubleSeries

/-! Actual Euler product convergence: genuine original primitive classes,
all j>=0 and both orientations. No supplied convergence field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.EulerDerivative
open WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral ModelZeta FunnelCompact PrimitiveBlocks Set Filter Complex

abbrev EulerIndex (s : Waist) := Classes.Primitive (actualFunnelGroup s) × ℕ

def baseFactor (s : Waist) (p : EulerIndex s) (z : ℂ) : ℂ :=
  waistBaseFactor (Classes.length (actualFunnelGroup s) p.1) p.2 z

def baseProduct (s : Waist) (z : ℂ) : ℂ := ∏' p : EulerIndex s, baseFactor s p z

lemma pair_majorant_summable (s : Waist) (a : ℝ) (ha : 1 < a) :
    Summable (fun p : EulerIndex s =>
      Real.exp (-a * Classes.length (actualFunnelGroup s) p.1) * Real.exp (-s.val) ^ p.2) := by
  obtain ⟨M, _hM, hb⟩ := compact_primitive_exponential_mass s.val a s.property ha
  have h1 := (hb s le_rfl).1
  have h2 := summable_geometric_of_lt_one (Real.exp_pos (-s.val)).le
    (Real.exp_lt_one_iff.mpr (by linarith [s.property]))
  apply (summable_prod_of_nonneg (fun _ => by positivity)).2
  refine ⟨fun p => h2.mul_left (Real.exp (-a * Classes.length (actualFunnelGroup s) p)), ?_⟩
  simp_rw [tsum_mul_left]
  exact h1.mul_right _

lemma pair_exponential_bound (s : Waist) (a : ℝ) (p : EulerIndex s) (z : ℂ)
    (hz : a ≤ z.re) :
    ‖Complex.exp (-((z + (p.2 : ℂ)) * (Classes.length (actualFunnelGroup s) p.1 : ℂ)))‖ ≤
      Real.exp (-a * Classes.length (actualFunnelGroup s) p.1) * Real.exp (-s.val) ^ p.2 := by
  rw [waist_exponential_norm, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl := Classes.length_pos (actualFunnelGroup s) p.1
  have hs := actual_primitive_length_ge_waist s p.1
  have hj : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) hl.le,
    mul_nonneg hj (sub_nonneg.mpr hs)]

lemma base_locally_uniform (s : Waist) (a : ℝ) (ha : 1 < a) :
    MultipliableLocallyUniformlyOn (baseFactor s) (rightHalfPlane a) := by
  have h := Summable.multipliableLocallyUniformlyOn_one_add
    (f := fun p : EulerIndex s => fun z : ℂ =>
      -Complex.exp (-((z + (p.2 : ℂ)) * (Classes.length (actualFunnelGroup s) p.1 : ℂ))))
    (K := rightHalfPlane a) (rightHalfPlane_isOpen a) (pair_majorant_summable s a ha)
    (Eventually.of_forall fun p z hz => by
      rw [norm_neg]
      exact pair_exponential_bound s a p z (le_of_lt hz))
    (fun _ => by fun_prop)
  change MultipliableLocallyUniformlyOn (fun p : EulerIndex s => fun z : ℂ =>
    1 - Complex.exp (-((z + (p.2 : ℂ)) * (Classes.length (actualFunnelGroup s) p.1 : ℂ))))
    (rightHalfPlane a)
  simpa only [sub_eq_add_neg] using h

lemma base_multipliable (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    Multipliable (fun p : EulerIndex s => baseFactor s p z) := by
  exact (base_locally_uniform s ((1 + z.re) / 2) (by linarith)).multipliable (by
    change (1 + z.re) / 2 < z.re
    linarith)

lemma base_factor_ne_zero (s : Waist) (p : EulerIndex s) (z : ℂ) (hz : 0 < z.re) :
    baseFactor s p z ≠ 0 :=
  waist_base_factor_ne_zero _ (Classes.length_pos _ p.1) _ z hz

lemma base_ne_zero (s : Waist) (z : ℂ) (hz : 1 < z.re) : baseProduct s z ≠ 0 := by
  unfold baseProduct
  apply tprod_one_add_ne_zero_of_summable
    (f := fun p : EulerIndex s => -Complex.exp
      (-((z + (p.2 : ℂ)) * (Classes.length (actualFunnelGroup s) p.1 : ℂ))))
  · intro p
    simpa only [baseFactor, waistBaseFactor, ← sub_eq_add_neg] using base_factor_ne_zero s p z (by linarith)
  · apply (pair_majorant_summable s z.re hz).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    rw [norm_neg]
    exact pair_exponential_bound s z.re p z le_rfl

lemma actual_euler_eq_base_square (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    actualEulerProduct s z = baseProduct s z ^ 2 := by
  have hm := base_multipliable s z hz
  have hs := (hm.pow 2).tprod_prod'
    (fun p => (waist_base_multipliable (Classes.length (actualFunnelGroup s) p)
      (Classes.length_pos _ p) z (show z ∈ rightHalfPlane 0 from by change 0 < z.re; linarith)).pow 2)
  change (∏' p : EulerIndex s, baseFactor s p z ^ 2) = actualEulerProduct s z at hs
  rw [← hs]
  exact hm.tprod_pow 2

lemma base_differentiableOn (s : Waist) (a : ℝ) (ha : 1 < a) :
    DifferentiableOn ℂ (baseProduct s) (rightHalfPlane a) := by
  apply (base_locally_uniform s a ha).hasProdLocallyUniformlyOn.differentiableOn
    ?_ (rightHalfPlane_isOpen a)
  exact Eventually.of_forall fun t => by
    simpa only [Finset.prod_fn] using
      DifferentiableOn.finsetProd (s := rightHalfPlane a)
        (fun p _ => by unfold baseFactor waistBaseFactor; fun_prop)

lemma actual_euler_ne_zero (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    actualEulerProduct s z ≠ 0 := by
  rw [actual_euler_eq_base_square s z hz]
  exact pow_ne_zero 2 (base_ne_zero s z hz)

end WP.V5.Spectral.EulerDerivative
