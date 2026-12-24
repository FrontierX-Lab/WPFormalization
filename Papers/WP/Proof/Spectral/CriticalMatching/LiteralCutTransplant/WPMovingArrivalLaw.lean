import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingArrivalPoint
import Papers.WP.Proof.Probability.NNRealWindowBasis
import Mathlib.MeasureTheory.Function.Floor

/-! Joint laws of the original moving-edge arrival point process. -/

noncomputable section

set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory
open WP.Probability WP.V5.Spectral.HeckeScalarProof WP.V5.Task2.CriticalMoving
open scoped ENNReal NNReal _root_.Topology

private theorem edgeConstant_pos : 0 < edgeIntensityConstant := by
  unfold edgeIntensityConstant
  positivity

private def roundArrivalCount (x : ℝ≥0∞) : ℕ :=
  Nat.floor (x.toReal + 1/2)

private theorem roundArrivalCount_natCast (k : ℕ) : roundArrivalCount (k : ℝ≥0∞) = k := by
  apply (Nat.floor_eq_iff (by positivity)).mpr
  rw [ENNReal.toReal_natCast]
  constructor <;> linarith

private theorem continuousAt_roundArrivalCount (k : ℕ) :
    ContinuousAt roundArrivalCount (k : ℝ≥0∞) := by
  have h := ENNReal.continuousAt_toReal (x := (k : ℝ≥0∞)) (by simp)
  rw [ContinuousAt, roundArrivalCount_natCast, nhds_discrete (α := ℕ), tendsto_pure]
  have hEvent : ∀ᶠ x in 𝓝 (k : ℝ≥0∞), x.toReal ∈ Ioo ((k : ℝ)-1/2) ((k : ℝ)+1/2) := by
    exact h.eventually (Ioo_mem_nhds (by simp) (by simp))
  filter_upwards [hEvent] with x hx
  apply (Nat.floor_eq_iff (by positivity)).mpr
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem roundArrivalCount_measurable : Measurable roundArrivalCount :=
  Nat.measurable_floor.comp (ENNReal.measurable_toReal.add measurable_const)

private theorem arrival_count_window (ξ : PointMeasure ℝ≥0) (hZero : ξ.toMeasure {0} = 0)
    (a b : ℚ) :
    ξ.count ℝ≥0 (nnrealRationalWindow a b) =
      ξ.count ℝ≥0 (nnrealPrefixWindow (Real.toNNReal (b : ℝ))) -
      ξ.count ℝ≥0 (nnrealPrefixWindow (Real.toNNReal (a : ℝ))) := by
  let A := nnrealPrefixWindow (Real.toNNReal (a : ℝ))
  let B := nnrealPrefixWindow (Real.toNNReal (b : ℝ))
  change ξ.count ℝ≥0 (nnrealRationalWindow a b) = ξ.count ℝ≥0 B - ξ.count ℝ≥0 A
  have hSet : (nnrealRationalWindow a b).carrier =ᵐ[ξ.toMeasure] B.carrier \ A.carrier := by
    filter_upwards [show ∀ᵐ x ∂ξ.toMeasure, x ≠ 0 from ae_iff.mpr (by simpa using hZero)] with x hx
    have hx' : (0 : ℝ) < x := lt_of_le_of_ne x.property (Ne.symm fun he => hx (Subtype.ext he))
    have cmp (r : ℝ) : x ≤ Real.toNNReal r ↔ (x : ℝ) ≤ r := by
      change (x : ℝ) ≤ (Real.toNNReal r : ℝ) ↔ _
      simp only [Real.coe_toNNReal', le_max_iff, hx'.not_ge, or_false]
    simp only [mem_nnrealRationalWindow, Set.mem_sdiff, A, B, nnrealPrefixWindow,
      mem_Iic, cmp, not_le]
    exact propext and_comm
  have hMass (V : RelCompactBorelWindow ℝ≥0) :
      ξ.toMeasure.real V.carrier = ξ.count ℝ≥0 V := by
    rw [measureReal_def, PointMeasure.count_spec, ENNReal.toReal_natCast]
  have hCount := measure_congr hSet
  by_cases hab : a ≤ b
  · have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hSub : A.carrier ⊆ B.carrier := Iic_subset_Iic.mpr (Real.toNNReal_mono hab')
    have hN : ξ.count ℝ≥0 A ≤ ξ.count ℝ≥0 B := by
      have h := measure_mono (μ := ξ.toMeasure) hSub
      rw [PointMeasure.count_spec ℝ≥0 ξ A, PointMeasure.count_spec ℝ≥0 ξ B] at h
      exact_mod_cast h
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sub hN, ← hMass, ← hMass, ← hMass,
      measureReal_def, hCount, ← measureReal_def]
    exact measureReal_sdiff hSub A.measurableSet (window_measure_lt_top _ _ B).ne
  · have hba' : (b : ℝ) ≤ a := by exact_mod_cast (le_of_not_ge hab)
    have hSub : B.carrier ⊆ A.carrier := Iic_subset_Iic.mpr (Real.toNNReal_mono hba')
    have hN : ξ.count ℝ≥0 B ≤ ξ.count ℝ≥0 A := by
      have h := measure_mono (μ := ξ.toMeasure) hSub
      rw [PointMeasure.count_spec ℝ≥0 ξ B, PointMeasure.count_spec ℝ≥0 ξ A] at h
      exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le hN]
    rw [sdiff_eq_empty.mpr hSub, measure_empty, PointMeasure.count_spec] at hCount
    exact_mod_cast hCount

private def arrivalThreshold (t : ℝ≥0) : ℝ :=
  if 0 < t then edgeIntensityConstant / (t : ℝ) else 1

private theorem arrivalThreshold_pos (t : ℝ≥0) : 0 < arrivalThreshold t := by
  unfold arrivalThreshold
  split
  · rename_i ht
    exact div_pos edgeConstant_pos (show (0 : ℝ) < (t : ℝ) from ht)
  · positivity

private def arrivalPrefixReadout (t : ℝ≥0) (z : ℝ≥0∞) : ℕ :=
  if 0 < t then roundArrivalCount z else 0

private theorem arrival_prefix_readout (ξ : PointMeasure EdgeDeficit)
    (hTail : ∀ a : ℝ, 0 < a → ξ.toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞) (t : ℝ≥0) :
    arrivalPrefixReadout t (ξ.toMeasure {x : EdgeDeficit | arrivalThreshold t ≤ x.val}) =
      (movingArrivalPoint ξ).count ℝ≥0 (nnrealPrefixWindow t) := by
  have h := movingArrivalPoint_prefix ξ hTail t
  change (movingArrivalPoint ξ).toMeasure (nnrealPrefixWindow t).carrier = _ at h
  rw [PointMeasure.count_spec] at h
  by_cases ht : 0 < t
  · rw [ite_eq_left ht] at h
    rw [arrivalPrefixReadout, ite_eq_left ht, arrivalThreshold, ite_eq_left ht, ← h,
      roundArrivalCount_natCast]
  · rw [ite_eq_right ht] at h
    rw [arrivalPrefixReadout, ite_eq_right ht]
    exact_mod_cast h.symm

private theorem movingEdgePoisson_finiteTails_ae :
    ∀ᵐ ξ ∂(movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)),
      ∀ a : ℝ, 0 < a → ξ.toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞ := by
  let r (k : ℕ) := ((k + 1 : ℕ) : ℝ)⁻¹
  have hPos (k : ℕ) : 0 < r k := inv_pos.mpr (by positivity)
  have hFin (k : ℕ) : ∀ᵐ ξ ∂(movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)),
      ξ.toMeasure {x : EdgeDeficit | r k ≤ x.val} < ∞ := by
    apply poisson_pointMeasure_finite_borel_ae EdgeDeficit movingEdgeIntensity movingEdgePoissonLaw
      movingEdgePoissonLaw_isPoisson _ (measurableSet_le measurable_const measurable_subtype_coe)
    rw [movingEdgeIntensity_upper_tail _ (hPos k)]
    exact ENNReal.ofReal_lt_top
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hAll : ∀ᵐ ξ ∂(movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)),
      ∀ k, ξ.toMeasure {x : EdgeDeficit | r k ≤ x.val} < ∞ := ae_all_iff.mpr hFin
  filter_upwards [hAll] with ξ hξ a ha
  obtain ⟨k,hk⟩ := (hr.eventually_lt_const ha).exists
  exact (measure_mono (fun _ hx => hk.le.trans hx)).trans_lt (hξ k)

private theorem finiteTail_is_nat (ξ : PointMeasure EdgeDeficit)
    (hf : ∀ a : ℝ, 0 < a → ξ.toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞)
    (a : ℝ) (ha : 0 < a) : ∃ k : ℕ, ξ.toMeasure {x : EdgeDeficit | a ≤ x.val} = k := by
  let t : ℝ≥0 := ⟨edgeIntensityConstant / a, (div_pos edgeConstant_pos ha).le⟩
  have ht : 0 < t := div_pos edgeConstant_pos ha
  have hh := movingArrivalPoint_prefix ξ hf t
  rw [ite_eq_left ht,
    show edgeIntensityConstant / (t : ℝ) = a from div_div_cancel₀ edgeConstant_pos.ne'] at hh
  change (movingArrivalPoint ξ).toMeasure (nnrealPrefixWindow t).carrier = _ at hh
  rw [PointMeasure.count_spec] at hh
  exact ⟨_, hh.symm⟩

private theorem movingArrivalPoint_no_zero (ξ : PointMeasure EdgeDeficit)
    (hf : ∀ a : ℝ, 0 < a → ξ.toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞) :
    (movingArrivalPoint ξ).toMeasure {0} = 0 := by
  rw [show ({0} : Set ℝ≥0) = Iic 0 by ext t; simp]
  simpa using movingArrivalPoint_prefix ξ hf 0

/-- Joint closed-tail convergence of the genuine deficit point process
gives vague convergence on the whole rate-one arrival-time carrier,
including compact windows through the origin. -/
theorem moving_arrival_law_of_joint_tails {Ω : ℕ → Type*} [∀ g, MeasurableSpace (Ω g)]
    (μ : (g : ℕ) → Measure (Ω g)) (X : (g : ℕ) → Ω g → PointMeasure EdgeDeficit)
    (hP : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g)) (hX : ∀ g, Measurable (X g))
    (hFinite : ∀ᶠ g in atTop, ∀ (ω : Ω g) (a : ℝ), 0 < a →
      (X g ω).toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞)
    (hLaw : ∀ (d : ℕ) (a : Fin d → ℝ), (∀ i, 0 < a i) →
      LawConverges μ (fun g ω i => (X g ω).toMeasure {x : EdgeDeficit | a i ≤ x.val})
        movingEdgePoissonLaw
        (fun (ξ : PointMeasure EdgeDeficit) i => ξ.toMeasure {x : EdgeDeficit | a i ≤ x.val})) :
    LawConverges μ (fun g ω => movingArrivalPoint (X g ω)) movingArrivalPoissonLaw id := by
  apply pointMeasure_lawConverges_of_basis_counts μ _ hP
    (Eventually.of_forall fun g => (measurable_movingArrivalPoint.comp (hX g)).aemeasurable)
    movingRateOneIntensity nnrealRationalWindows (nnrealRationalWindows_basis _)
    movingArrivalPoissonLaw
  intro d B hB
  choose cuts hc using hB
  let lo (i : Fin d) := Real.toNNReal (cuts i).1
  let hi (i : Fin d) := Real.toNNReal (cuts i).2
  let ends : Fin (d+d) → ℝ≥0 := Fin.addCases hi lo
  let thresholds : Fin (d+d) → ℝ := arrivalThreshold ∘ ends
  let V (ξ : PointMeasure EdgeDeficit) (i : Fin (d+d)) :=
    ξ.toMeasure {x : EdgeDeficit | thresholds i ≤ x.val}
  let E (i : Fin (d+d)) (z : Fin (d+d) → ℝ≥0∞) := arrivalPrefixReadout (ends i) (z i)
  let D (z : Fin (d+d) → ℝ≥0∞) (i : Fin d) := E (i.castAdd d) z - E (i.natAdd d) z
  have hV : Measurable V := Measurable.of_eval fun i =>
    pointMeasure_borel_eval_measurable (measurableSet_le measurable_const measurable_subtype_coe)
  have hE (i : Fin (d+d)) : Measurable (E i) := by
    by_cases he : 0 < ends i
    · simpa only [E, arrivalPrefixReadout, ite_eq_left he, Function.comp_def] using
        roundArrivalCount_measurable.comp (measurable_pi_apply i)
    · simpa only [E, arrivalPrefixReadout, ite_eq_right he] using
        (measurable_const : Measurable (fun _ : Fin (d+d) → ℝ≥0∞ => (0 : ℕ)))
  let difference (p : ℕ × ℕ) := p.1 - p.2
  have hDifference : Continuous difference := continuous_of_discreteTopology
  have hD : Measurable D :=
    Measurable.of_eval fun i =>
      hDifference.measurable.comp ((hE (i.castAdd d)).prodMk (hE (i.natAdd d)))
  have hC (ξ : PointMeasure EdgeDeficit)
      (hf : ∀ a : ℝ, 0 < a → ξ.toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞) :
      ContinuousAt D (V ξ) := by
    have he (i : Fin (d+d)) : ContinuousAt (E i) (V ξ) := by
      by_cases ht : 0 < ends i
      · obtain ⟨k, hk⟩ := finiteTail_is_nat ξ hf (thresholds i) (arrivalThreshold_pos _)
        change V ξ i = (k : ℝ≥0∞) at hk
        have hR : ContinuousAt roundArrivalCount (V ξ i) :=
          hk.symm ▸ continuousAt_roundArrivalCount k
        have hProj : ContinuousAt (fun z : Fin (d+d) → ℝ≥0∞ => z i) (V ξ) :=
          (continuous_apply i).continuousAt
        simpa only [E, arrivalPrefixReadout, ite_eq_left ht, Function.comp_def] using
          ContinuousAt.comp (f := fun z : Fin (d + d) → ℝ≥0∞ => z i) (x := V ξ) hR hProj
      · simpa only [E, arrivalPrefixReadout, ite_eq_right ht] using
          (continuousAt_const : ContinuousAt (fun _ : Fin (d+d) → ℝ≥0∞ => (0 : ℕ)) (V ξ))
    exact continuousAt_pi.mpr fun i =>
      hDifference.continuousAt.comp ((he (i.castAdd d)).prodMk (he (i.natAdd d)))
  have hRead (ξ : PointMeasure EdgeDeficit)
      (hf : ∀ a : ℝ, 0 < a → ξ.toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞) :
      D (V ξ) = windowCountVector ℝ≥0 B (movingArrivalPoint ξ) := by
    funext i
    have hEndHi : ends (i.castAdd d) = hi i := Fin.addCases_left i
    have hEndLo : ends (i.natAdd d) = lo i := Fin.addCases_right i
    change E (i.castAdd d) (V ξ) - E (i.natAdd d) (V ξ) =
      (movingArrivalPoint ξ).count ℝ≥0 (B i)
    simpa only [E, V, thresholds, Function.comp_apply, hEndHi, hEndLo,
      arrival_prefix_readout ξ hf, ← hc i, hi, lo] using
      (arrival_count_window (movingArrivalPoint ξ) (movingArrivalPoint_no_zero ξ hf)
        (cuts i).1 (cuts i).2).symm
  have hT := lawConverges_comp_of_eventually_ae_continuous μ (fun g ω => V (X g ω))
    movingEdgePoissonLaw V D hP (Eventually.of_forall fun g => (hV.comp (hX g)).aemeasurable)
    hV.aemeasurable hD (movingEdgePoisson_finiteTails_ae.mono hC)
    (hLaw _ thresholds (fun _ => arrivalThreshold_pos _))
  intro f
  have hLimit :
      (∫ ζ, f (windowCountVector ℝ≥0 B ζ) ∂(movingArrivalPoissonLaw : Measure _)) =
      ∫ ξ, f (D (V ξ)) ∂(movingEdgePoissonLaw : Measure _) := by
    rw [movingArrivalPoissonLaw, ProbabilityMeasure.toMeasure_map,
      integral_map measurable_movingArrivalPoint.aemeasurable]
    · apply integral_congr_ae
      filter_upwards [movingEdgePoisson_finiteTails_ae] with ξ hx
      rw [hRead ξ hx]
    · exact (f.continuous.measurable.comp (Measurable.of_eval fun i =>
        pointMeasure_vague_count_measurable (B i))).aestronglyMeasurable
  rw [hLimit]
  apply (hT f).congr'
  filter_upwards [hFinite] with g hg
  exact integral_congr_ae (Eventually.of_forall fun ω => congrArg f (hRead (X g ω) (hg ω)))

end WP.V5.Stage1.LiteralCutTransplant
