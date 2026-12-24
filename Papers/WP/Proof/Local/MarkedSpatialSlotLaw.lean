import Papers.WP.Proof.Local.MarkedSpatialSpineMoments

/-! The mark and slot form a single discrete probability law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

structure Slot where
  mark : ℕ × ℕ
  rank : Fin mark.1

instance : MeasurableSpace Slot := ⊤
instance : MeasurableSingletonClass Slot := ⟨fun _ => trivial⟩
instance : Countable Slot := by
  refine Function.Injective.countable (f := fun s : Slot => (s.mark, s.rank.val)) ?_
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have he : a = b := (Prod.mk.inj h).1
  subst b
  exact congrArg (Slot.mk a) (Fin.ext (Prod.mk.inj h).2)

def slotLaw : Measure Slot :=
  Measure.sum fun m : ℕ × ℕ =>
    ordinaryMarkedOffspringWeight m • Measure.sum fun i : Fin m.1 => Measure.dirac ⟨m,i⟩

theorem slotLaw_integral (F : Slot → ℝ≥0∞) :
    (∫⁻ z, F z ∂slotLaw) = oneStep (fun m i => F ⟨m,i⟩) := by
  rw [slotLaw,lintegral_sum_measure]
  apply tsum_congr
  intro m
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_sum_measure,tsum_fintype]
  simp only [lintegral_dirac]

instance slotLaw_probability : IsProbabilityMeasure slotLaw := by
  constructor
  simpa only [lintegral_const,one_mul,oneStep_one] using slotLaw_integral (fun _ => 1)

def slotMoment (r : ℕ) (z : Slot) : ℝ := (slotPower (r+1) z.mark z.rank).toReal

theorem slotLaw_moment (r q : ℕ) :
    Integrable (fun z => slotMoment r z ^ (q+1)) slotLaw := by
  refine (lintegral_ofReal_ne_top_iff_integrable (f := fun z => slotMoment r z ^ (q+1))
    (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun z => pow_nonneg (ENNReal.toReal_nonneg) (q+1))).mp ?_
  rw [slotLaw_integral]
  apply ne_top_of_le_ne_top (oneStep_conditional_power r q)
  apply ENNReal.tsum_le_tsum
  intro m
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum
  intro i _
  dsimp only [slotMoment]
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  exact pow_le_pow_left' ENNReal.ofReal_toReal_le _

theorem slotLaw_mean (r : ℕ) :
    (∫ z, slotMoment r z ∂slotLaw) = (oneStep (slotPower (r+1))).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := slotMoment r)
    (ae_of_all _ fun z => ENNReal.toReal_nonneg)
    (measurable_of_countable _).aestronglyMeasurable,slotLaw_integral]
  apply congrArg ENNReal.toReal
  apply tsum_congr
  intro m
  by_cases hm : ordinaryMarkedOffspringWeight m = 0
  · rw [hm,zero_mul,zero_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ =>
    ENNReal.ofReal_toReal (slotPower_ne_top r m hm i))

theorem slotLaw_variance :
    (∫ z, slotMoment 1 z ∂slotLaw) = actualBlackKestenLabelSecondMoment.toReal := by
  rw [slotLaw_mean,oneStep_variance]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
