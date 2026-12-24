import Papers.WP.Proof.RandomGeometry.V5Dense.MovingCapSecond

/-! A moving band with diverging intensity and vanishing absolute nested-pair error
provides arbitrarily many actual planar caps with no strict nesting. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseCapCount
open Set Filter MeasureTheory WP WP.External WP.RandomGeometry WP.V5.DenseGeometry Mobile
open WP.V5.DenseShifts
open scoped Topology ENNReal

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- Both a fixed-order shortfall and the occurrence of any nested pair are negligible. -/
theorem moving_cap_failure (C : CollarGeometry G H T) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (K L : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hL : Tendsto L atTop (𝓝 0))
    (hLp : ∀ᶠ g in atTop, 0 < L g)
    (hε : Tendsto (fun g => denseEpsilon g (n g) * K g) atTop (𝓝 0))
    (hμ : Tendsto (fun g => denseQ g (n g) * (L g) ^ 2 * (K g) ^ (-3 / 2 : ℝ)) atTop atTop)
    (hN : Tendsto (fun g =>
      denseQ g (n g) * (L g) ^ 2 * (K g) ^ (-3 / 2 : ℝ) * (L g) ^ 2) atTop (𝓝 0)) (r : ℕ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | (movingCaps K L (H := H) X).card < r ∨ (movingNestedPairs K L (H := H) X).card ≠ 0})
      atTop (𝓝 0) := by
  let μ g := wpProbability G g (n g)
  let m g := ∫ X : G.Moduli g (n g) (fun _ => 0), (capCount K L H X : ℝ) ∂μ g
  let B g := {X : G.Moduli g (n g) (fun _ => 0) | 1/2 ≤ |(capCount K L H X : ℝ) / m g - 1|}
  have hm : Tendsto m atTop atTop :=
    moving_cap_count_mean_tendsto_atTop K L H T MI n hn hK hL hLp hε hμ
  have hb : Tendsto (fun g => (μ g).real (B g)) atTop (𝓝 0) :=
    moving_cap_count_concentration K L T MI C n hn hK hL hLp hε hμ (1/2) (by norm_num)
  have hb' := ENNReal.tendsto_ofReal hb
  rw [ENNReal.ofReal_zero] at hb'
  obtain ⟨D, _, hbound⟩ :=
    moving_nested_path_mean_le_cap_mean K L T MI n hn hK hL hLp hε
  have ht := (moving_cap_count_mean_mul_length K L H T MI n hn hK hL hLp hε hN).const_mul D
  rw [mul_zero] at ht
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  have hsum := hb'.add ht'
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun _ => zero_le
  have hshort : 0 < 2 * Real.arsinh 1 :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  filter_upwards [hbound, hm.eventually_gt_atTop (2 * (r:ℝ)),
    eventually_ge_atTop (17:ℕ), hL.eventually_lt_const hshort] with g hg hmg hg₀ hl
  let : IsFiniteMeasure (μ g) := wpProbability_isFinite G g (n g)
  change μ g _ ≤ ENNReal.ofReal ((μ g).real (B g)) + ENNReal.ofReal (D * (m g * (L g) ^ 2))
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ← mul_assoc]
  refine (measure_union_le _ _).trans (add_le_add (measure_mono ?_) ?_)
  · intro X hx
    change (movingCaps K L (H := H) X).card < r at hx
    rw [moving_caps_card] at hx
    have hmpos : 0 < m g := (show 0 ≤ 2 * (r:ℝ) by positivity).trans_lt hmg
    have hsmall : (capCount K L H X : ℝ) / m g < 1/2 :=
      (div_lt_iff₀ hmpos).mpr (by linarith [show (capCount K L H X : ℝ) < r by exact_mod_cast hx])
    exact (show 1/2 ≤ -((capCount K L H X : ℝ) / m g - 1) by linarith).trans (neg_le_abs _)
  · have hpath := mul_meas_ge_le_lintegral (μ := μ g)
      (moving_nested_path_count_measurable K L T MI (g:=g) (n:=n g)) 1
    rw [one_mul] at hpath
    refine (measure_mono ?_).trans (hpath.trans hg)
    intro X hx
    change (movingNestedPairs K L (H := H) X).card ≠ 0 at hx
    refine le_trans ?_ (moving_nested_pairs_card_le_path_count K L T C hg₀ X hl)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx

end WP.V5.DenseCapCount
