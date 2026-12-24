import Papers.WP.Proof.Local.MarkedSpatialPowers
import Papers.WP.Proof.Local.MarkedSpatialSpine

/-! Normalization and conditional edge moments of the spine law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring
open Common VertexRoot CyclicReroot CutRootComparison WP.V5.Brownian.BC.Geometry

namespace MarkedSpatialShape

def slotMean (f : ℝ → ℝ≥0∞) : SlotWeight :=
  fun m j => ∫⁻ x, f (x j) ∂actualMarkedOrdinaryDisplacementLaw m

theorem oneStep_slotMean {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    oneStep (slotMean f) =
      ∫⁻ d, f (actualBlackMutantPhysicalLabelIncrement d) ∂blackMutantRootMeasure := by
  rw [kesten_marked_rank_integral hf,oneStep, ENNReal.tsum_prod']
  rfl

theorem oneStep_one : oneStep (fun _ _ => 1) = 1 := by
  let := original_blackMutantRootMeasure_probability
  have hh := oneStep_slotMean (f := fun _ => 1) measurable_const
  rw [lintegral_const,measure_univ,mul_one] at hh
  refine Eq.trans ?_ hh
  apply tsum_congr
  intro m
  by_cases hm : ordinaryMarkedOffspringWeight m = 0
  · rw [hm,zero_mul,zero_mul]
  let := actualMarkedOrdinaryDisplacementLaw_isProbability m hm
  simp [slotMean]

def slotPower (r : ℕ) : SlotWeight :=
  slotMean fun x => ENNReal.ofReal (|x| ^ r)

theorem oneStep_variance :
    oneStep (slotPower 2) = actualBlackKestenLabelSecondMoment := by
  rw [slotPower,oneStep_slotMean (f := fun x => ENNReal.ofReal (|x| ^ 2))
    (ENNReal.measurable_ofReal.comp
    (measurable_id.abs.pow_const (2 : ℕ)))]
  simp only [sq_abs,actualBlackKestenLabelSecondMoment]

theorem oneStep_power (r : ℕ) : oneStep (slotPower (r+1)) ≠ ∞ := by
  rw [slotPower,oneStep_slotMean (f := fun x => ENNReal.ofReal (|x| ^ (r+1)))
    (ENNReal.measurable_ofReal.comp
    (measurable_id.abs.pow_const (r+1)))]
  exact AngularMoments.kesten_abs_pow_succ r

theorem slotPower_ne_top (r : ℕ) (m : ℕ × ℕ)
    (hm : ordinaryMarkedOffspringWeight m ≠ 0) (j : Fin m.1) :
    slotPower (r+1) m j ≠ ∞ := by
  have h := ne_top_of_le_ne_top (oneStep_power r)
    (ENNReal.le_tsum (f := fun m => ordinaryMarkedOffspringWeight m * ∑ j, slotPower (r+1) m j) m)
  apply ne_top_of_le_ne_top _ (Finset.single_le_sum (f := slotPower (r+1) m)
    (fun _ _ => bot_le) (Finset.mem_univ j))
  exact fun he => h (by rw [he,ENNReal.mul_top hm])


theorem slotPower_integrable (r : ℕ) (m : ℕ × ℕ)
    (hm : ordinaryMarkedOffspringWeight m ≠ 0) (j : Fin m.1) :
    Integrable (fun x : Fin m.1 → ℝ => |x j| ^ (r+1))
      (actualMarkedOrdinaryDisplacementLaw m) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (f := fun x : Fin m.1 → ℝ => |x j| ^ (r+1)) (μ := actualMarkedOrdinaryDisplacementLaw m)
    ((measurable_pi_apply j).abs.pow_const (r+1)).aestronglyMeasurable
    (ae_of_all _ fun x => pow_nonneg (abs_nonneg (x j)) (r+1))).mp
  exact slotPower_ne_top r m hm j

theorem slotPower_pow_le (r q : ℕ) (m : ℕ × ℕ)
    (hm : ordinaryMarkedOffspringWeight m ≠ 0) (j : Fin m.1) :
    (slotPower (r+1) m j) ^ (q+1) ≤ slotPower ((r+1)*(q+1)) m j := by
  let μ := actualMarkedOrdinaryDisplacementLaw m
  let := actualMarkedOrdinaryDisplacementLaw_isProbability m hm
  let F (x : Fin m.1 → ℝ) := |x j| ^ (r+1)
  have hI : Integrable F μ := slotPower_integrable r m hm j
  have hp : Integrable (fun x => F x ^ (q+1)) μ := by
    simp only [F,← pow_mul]
    have he : (r+1)*(q+1) = (r+1)*q+r+1 := by ring
    rw [he]
    exact slotPower_integrable _ m hm j
  have hn : 0 ≤ᵐ[μ] F := ae_of_all _ fun x => pow_nonneg (abs_nonneg _) _
  have hj := (convexOn_pow (𝕜 := ℝ) (q+1)).map_integral_le
    (continuous_id.pow _).continuousOn isClosed_Ici hn hI hp
  have hl := ENNReal.ofReal_le_ofReal hj
  change ENNReal.ofReal ((∫ x, F x ∂μ) ^ (q+1)) ≤
    ENNReal.ofReal (∫ x, F x ^ (q+1) ∂μ) at hl
  rw [ENNReal.ofReal_pow (integral_nonneg_of_ae hn),
    ofReal_integral_eq_lintegral_ofReal hI hn,
    ofReal_integral_eq_lintegral_ofReal hp (hn.mono fun x hx => pow_nonneg hx _)] at hl
  simp only [F,← pow_mul] at hl
  exact hl

theorem oneStep_conditional_power (r q : ℕ) :
    oneStep (fun m j => slotPower (r+1) m j ^ (q+1)) ≠ ∞ := by
  have he : (r+1)*(q+1) = (r+1)*q+r+1 := by ring
  have h : oneStep (slotPower ((r+1)*(q+1))) ≠ ∞ := by rw [he]; exact oneStep_power _
  apply ne_top_of_le_ne_top h
  apply ENNReal.tsum_le_tsum
  intro m
  by_cases hm : ordinaryMarkedOffspringWeight m = 0
  · rw [hm,zero_mul,zero_mul]
  exact mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => slotPower_pow_le r q m hm j)

end MarkedSpatialShape
end WP.V5.Brownian.BC.OrdinaryOffspring
