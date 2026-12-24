import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningHeadUniform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The physical-height envelope of the normalization in Appendix O.
The tail here is on the actual first angular pair, with the same
fixed-size tree law as the original cusped surface chart. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal Classical

namespace WP.V5.Brownian.BC.OpeningHead

/-- The source triangle has finite corner height
`tan ((π - α - β) / 2) / 2`. The other lower side has height at most 1.
The value off the admissible angular triangle is set to 1. -/
def openingLeafHeight (p : Pair) : ℝ :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1+p.2 ∧ p.1+p.2 < Real.pi then
    max 1 (Real.tan ((Real.pi - (p.1+p.2))/2) / 2)
  else 1

theorem openingLeafHeight_measurable : Measurable openingLeafHeight := by
  unfold openingLeafHeight
  have hD : MeasurableSet {p : Pair | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1+p.2 ∧ p.1+p.2 < Real.pi} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
          (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)))
  apply Measurable.ite hD _ measurable_const
  have hm : Measurable (fun p : Pair => (Real.pi-(p.1+p.2))/2) := by fun_prop
  have hTan : Measurable (fun x : ℝ => Real.tan x) := by
    simp only [Real.tan_eq_sin_div_cos]
    fun_prop
  exact measurable_const.max ((hTan.comp hm).div_const 2)

/-- On an actual nondegenerate first-angle pair, large height forces the
sum of the two angles below the reciprocal height threshold. -/
theorem openingLeafHeight_high_small_angles {H : ℝ} (hH : 2 ≤ H) (p : Pair)
    (hh : H < openingLeafHeight p) :
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 < H⁻¹ := by
  unfold openingLeafHeight at hh
  split_ifs at hh with hp
  · have hHt : H < Real.tan ((Real.pi - (p.1+p.2))/2) / 2 := by
      by_contra! h
      exact not_lt_of_ge (max_le (by linarith only [hH]) h) hh
    rw [show (Real.pi-(p.1+p.2))/2=Real.pi/2-(p.1+p.2)/2 by ring,
      Real.tan_pi_div_two_sub] at hHt
    let x := (p.1+p.2)/2
    change H < (Real.tan x)⁻¹/2 at hHt
    have hx : 0 < x := div_pos hp.2.2.1 (by norm_num)
    have hxπ : x < Real.pi/2 := div_lt_div_of_pos_right hp.2.2.2 (by norm_num)
    have hTan := Real.le_tan hx.le hxπ
    have hTanPos : 0 < Real.tan x := hx.trans_le hTan
    have h2 : H < 1/(2*Real.tan x) := by
      simpa only [one_div,mul_inv,div_eq_mul_inv,mul_comm,one_mul] using hHt
    have hmul : H * (2 * Real.tan x) < 1 := (lt_div_iff₀ (by positivity)).mp h2
    have hsum : p.1+p.2 ≤ 2*Real.tan x := by dsimp only [x] at hTan; linarith only [hTan]
    refine ⟨hp.1,hp.2.1,?_⟩
    rw [←one_div]
    apply (lt_div_iff₀ (by linarith only [hH] : 0 < H)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hsum (by linarith only [hH])).trans_lt hmul
  · linarith only [hH,hh]

/-- The actual angular height envelope has the original uniform inverse
square tail. This does not presume any coupling of the cusped and
positive-boundary surface measures. -/
theorem original_opening_leaf_height_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ H : ℝ, 2 ≤ H →
      fixedSizeTreeMeasure 0 N {t | H < openingLeafHeight (openingHeadAngles t)} ≤
        ENNReal.ofReal (C/H^2) := by
  obtain ⟨C,hC,hBound⟩ := openingHeadDensity_uniform_bound
  refine ⟨C,hC,?_⟩
  intro N hN H hH
  let u := H⁻¹
  let B : Set Pair := Icc 0 u ×ˢ Icc 0 u
  have hUp : 0 ≤ u := inv_nonneg.mpr (by linarith only [hH])
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hEvent : {t : FiniteTree | H < openingLeafHeight (openingHeadAngles t)} ⊆
      openingHeadAngles ⁻¹' B := by
    intro t ht
    obtain ⟨h₁,h₂,hSum⟩ := openingLeafHeight_high_small_angles hH (openingHeadAngles t) ht
    exact ⟨⟨h₁,by linarith only [h₂,hSum]⟩,⟨h₂,by linarith only [h₁,hSum]⟩⟩
  have hvol : (volume : Measure Pair) B = ENNReal.ofReal (u^2) := by
    change (volume : Measure Pair) (Icc 0 u ×ˢ Icc 0 u) = _
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,sub_zero,
      pow_two,ENNReal.ofReal_mul hUp]
  calc
    _ ≤ fixedSizeTreeMeasure 0 N (openingHeadAngles ⁻¹' B) := measure_mono hEvent
    _ = ((fixedSizeTreeMeasure 0 N).map openingHeadAngles) B :=
      (Measure.map_apply openingHeadAngles_measurable hB).symm
    _ = ∫⁻ p in B, openingHeadDensity N p := by
      rw [original_opening_head_angle_law N hN,withDensity_apply _ hB]
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal C := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB] with p hp
      exact hBound N hN p hp.1.1 hp.2.1
    _ = _ := by
      rw [setLIntegral_const,hvol,←ENNReal.ofReal_mul hC.le]
      unfold u
      rw [inv_pow,div_eq_mul_inv]

end WP.V5.Brownian.BC.OpeningHead
