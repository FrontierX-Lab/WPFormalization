import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryTwoTypeSpatialLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryAngularManyToOne
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.NativeMoments

/-! The marked original Kesten step and the ordered spatial offspring
law give the same edge moment, down to every degree and child rank. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped ENNReal BigOperators Function

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot CutRootComparison CodeCoordinates
open WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

private def angularEdgeWeight (f : ℝ → ℝ≥0∞) (r : OrdinaryRootForest) : ℝ≥0∞ :=
  ∑ j : OrdinaryRootBlackSlot r.1.1 r.1.2,
    f (actualBlackMutantPhysicalLabelIncrement (actualOrdinaryMarkedPhysicalChild r j))

private theorem measurable_angularEdgeWeight {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (angularEdgeWeight f) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  let P := ordinaryRootTagPatch p
  let J := OrdinaryRootBlackSlot p.1 p.2
  let X := Coordinates p.1 × (J → FiniteTree)
  let F (j : J) (x : X) : BlackMutantRootSeed :=
    ⟨P,x.1,ordinaryRootOutgoingBlackPortEquiv p j⟩
  have hF (j : J) : Measurable (F j) :=
    (WP.V5.BC.measurable_sigma_inclusion P).comp (measurable_fst.prodMk measurable_const)
  change Measurable (fun x : X => ∑ j : J, f (actualBlackMutantPhysicalLabelIncrement (F j x)))
  exact Finset.measurable_sum _ fun j _ =>
    (hf.comp measurable_actualBlackMutantPhysicalLabelIncrement).comp (hF j)

private theorem angularEdgeWeight_eq_rank_sum (f : ℝ → ℝ≥0∞) (r : OrdinaryRootForest)
    (k : ℕ) (hk : r ∈ ordinaryRootOffspringCountSet k) :
    angularEdgeWeight f r = ∑ i : Fin k, f (ordinaryRootDisplacementVector k r i) := by
  let J := OrdinaryRootBlackSlot r.1.1 r.1.2
  have hLen : (ordinaryRootBlackOrder r.1).length = k := hk
  let e := (finCongr hLen.symm).trans (ordinaryRootBlackOrderEquiv r.1)
  let g (j : J) :=
    f (actualBlackMutantPhysicalLabelIncrement (actualOrdinaryMarkedPhysicalChild r j))
  unfold angularEdgeWeight
  rw [← e.sum_comp g]
  apply Finset.sum_congr rfl
  intro i _
  change g (ordinaryRootBlackOrderEquiv r.1 (finCongr hLen.symm i)) = _
  rw [show ordinaryRootDisplacementVector k r i =
    ordinaryAngularOutgoingLabel ((finCongr hLen.symm i).val + 1) (ordinaryRootPatchReadout r)
      from rfl, ordinaryAngularOutgoingLabel_eq_originalChild]

/-- The exact one-step Kesten edge expectation equals the degree-weighted
sum of the actual ordered displacement expectations. The rank is sampled
by the original size bias, and no independence between siblings is used. -/
theorem actualBlackKestenLabel_lintegral_eq_spatialRank_sum
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ d, f (actualBlackMutantPhysicalLabelIncrement d) ∂blackMutantRootMeasure) =
      ∑' k : ℕ, actualAlternatingOffspringLaw false {k} *
        ∑ j : Fin k, ∫⁻ x, f (x j) ∂actualAlternatingDisplacementLaw false k := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let ν := μ.map ordinaryRootReadout
  let S := ordinaryRootOffspringCountSet
  let F := angularEdgeWeight f
  have hF := measurable_angularEdgeWeight hf
  have h := actualOrdinaryAngularGenerationWeight_integral
    (hf.comp measurable_actualBlackMutantPhysicalLabelIncrement) 1
  rw [pow_one] at h
  change (∫⁻ t, ∑ j : OrdinaryRootBlackSlot (ordinaryRootReadout t).1.1
    (ordinaryRootReadout t).1.2,
    f (actualBlackMutantPhysicalLabelIncrement
      (actualOrdinaryMarkedPhysicalChild (ordinaryRootReadout t) j)) * 1 ∂μ) = _ at h
  simp only [mul_one] at h
  have hRoot : (∫⁻ r, F r ∂ν) =
      ∫⁻ d, f (actualBlackMutantPhysicalLabelIncrement d) ∂blackMutantRootMeasure := by
    rw [lintegral_map hF measurable_ordinaryRootReadout]
    exact h
  rw [← hRoot]
  have hD : Pairwise (Disjoint on S) := by
    intro k l hkl
    exact Set.disjoint_left.mpr fun r hr hs => hkl ((show
      (ordinaryRootBlackOrder r.1).length = k from hr).symm.trans hs)
  have hAll : (⋃ k, S k) = univ := by
    ext r
    exact iff_of_true (Set.mem_iUnion.mpr ⟨(ordinaryRootBlackOrder r.1).length,rfl⟩) trivial
  have hMeas (k : ℕ) : MeasurableSet (S k) := measurableSet_ordinaryRootOffspringCountSet k
  have hParts : ν = Measure.sum fun k => ν.restrict (S k) := by
    rw [← Measure.restrict_iUnion hD hMeas,hAll,Measure.restrict_univ]
  conv_lhs => rw [hParts,lintegral_sum_measure]
  apply tsum_congr
  intro k
  let p := ν (S k)
  let D := ordinaryRootDisplacementVector k
  let V (x : Fin k → ℝ) := ∑ i, f (x i)
  have hVj (j : Fin k) : Measurable (fun x : Fin k → ℝ => f (x j)) :=
    hf.comp (measurable_pi_apply j)
  have hV : Measurable V := Finset.measurable_sum _ fun j _ => hVj j
  have hDisp : Measurable D := Measurable.of_eval fun i =>
    (measurable_ordinaryAngularOutgoingLabel (i.val+1)).comp measurable_ordinaryRootPatchReadout
  let A (r : OrdinaryRootForest) := (ordinaryRootBlackOrder r.1).length
  have hA : Measurable A := by
    apply WP.V5.BC.measurable_sigma_sections
    intro r
    change Measurable (fun _ => (ordinaryRootBlackOrder r).length)
    exact measurable_const
  have hp : actualAlternatingOffspringLaw false {k} = p :=
    Measure.map_apply hA (measurableSet_singleton k)
  rw [hp,← lintegral_finsetSum _ (fun j _ => hVj j)]
  change (∫⁻ r, F r ∂ν.restrict (S k)) =
    p * (∫⁻ x, V x ∂((p⁻¹ • ν.restrict (S k)).map D))
  have hEq : F =ᵐ[ν.restrict (S k)] V ∘ D := by
    filter_upwards [ae_restrict_mem (hMeas k)] with r hr
    exact angularEdgeWeight_eq_rank_sum f r k hr
  rw [lintegral_congr_ae hEq,lintegral_map hV hDisp,lintegral_smul_measure,smul_eq_mul]
  by_cases h0 : p = 0
  · have hRest : ν.restrict (S k) = 0 := Measure.restrict_eq_zero.mpr h0
    simp [hRest,h0]
  · let _ : IsProbabilityMeasure μ :=
      CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
    let _ : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff measurable_ordinaryRootReadout.aemeasurable).mpr
        inferInstance
    rw [← mul_assoc,ENNReal.mul_inv_cancel h0 (measure_ne_top ν _),one_mul]
    rfl

/-- The spatial parameter is the second moment of the exact original
physical label of a uniformly addressed size-biased black child. -/
def actualBlackKestenLabelSecondMoment : ℝ≥0∞ :=
  ∫⁻ d, ENNReal.ofReal (actualBlackMutantPhysicalLabelIncrement d ^ 2) ∂blackMutantRootMeasure

theorem actualBlackKestenLabelSecondMoment_eq_spatialRank_sum :
    actualBlackKestenLabelSecondMoment =
      ∑' k : ℕ, actualAlternatingOffspringLaw false {k} *
        ∑ j : Fin k, ∫⁻ x, ENNReal.ofReal (x j ^ 2) ∂actualAlternatingDisplacementLaw false k :=
  actualBlackKestenLabel_lintegral_eq_spatialRank_sum (ENNReal.measurable_ofReal.comp
    (measurable_id.pow_const (2 : ℕ)))

/-- The local centering of the ordered displacements gives exact
sign symmetry of the original size-biased physical Kesten increment. -/
theorem actualBlackKestenLabel_measure_symmetric :
    (blackMutantRootMeasure.map actualBlackMutantPhysicalLabelIncrement).map
        (fun x : ℝ => -x) = blackMutantRootMeasure.map actualBlackMutantPhysicalLabelIncrement := by
  let Δ := actualBlackMutantPhysicalLabelIncrement
  have hΔ : Measurable Δ := measurable_actualBlackMutantPhysicalLabelIncrement
  ext U hU
  let F : ℝ → ℝ≥0∞ := U.indicator fun _ => 1
  have hF : Measurable F := measurable_const.indicator hU
  change ((blackMutantRootMeasure.map Δ).map (fun x : ℝ => -x)) U =
    (blackMutantRootMeasure.map Δ) U
  simp_rw [← lintegral_indicator_one hU]
  change ∫⁻ x, F x ∂(blackMutantRootMeasure.map Δ).map (fun x : ℝ => -x) =
    ∫⁻ x, F x ∂blackMutantRootMeasure.map Δ
  have hFNeg : Measurable (fun x : ℝ => F (-x)) := hF.comp measurable_neg
  rw [lintegral_map hF measurable_neg,lintegral_map hFNeg hΔ,
    lintegral_map hF hΔ,actualBlackKestenLabel_lintegral_eq_spatialRank_sum hFNeg,
    actualBlackKestenLabel_lintegral_eq_spatialRank_sum hF]
  apply tsum_congr
  intro k
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let ν := actualAlternatingDisplacementLaw false k
  let q (x : Fin k → ℝ) := x j
  have hq : Measurable q := measurable_pi_apply j
  change (∫⁻ x, F (-(q x)) ∂ν) = ∫⁻ x, F (q x) ∂ν
  calc
    _ = ∫⁻ x, F (-x) ∂ν.map q := (lintegral_map (μ := ν) hFNeg hq).symm
    _ = ∫⁻ x, F x ∂(ν.map q).map (fun x : ℝ => -x) :=
      (lintegral_map (μ := ν.map q) hF measurable_neg).symm
    _ = _ := by
      rw [show (ν.map q).map (fun x : ℝ => -x) = ν.map q from
        actualAlternatingDisplacementLaw_marginal_symmetric false k j,lintegral_map hF hq]

/-- The original size-biased increment is exactly centered. -/
theorem actualBlackKestenLabel_mean_zero :
    (∫ x, actualBlackMutantPhysicalLabelIncrement x ∂blackMutantRootMeasure) = 0 := by
  let Δ := actualBlackMutantPhysicalLabelIncrement
  let ν := blackMutantRootMeasure.map Δ
  have hΔ : Measurable Δ := measurable_actualBlackMutantPhysicalLabelIncrement
  have h := integral_map (μ := ν) (measurable_neg : Measurable (fun x : ℝ => -x)).aemeasurable
    (f := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable
  have hSym : ν.map (fun x : ℝ => -x) = ν := actualBlackKestenLabel_measure_symmetric
  rw [hSym] at h
  change (∫ x, x ∂ν) = ∫ x, -x ∂ν at h
  rw [integral_neg] at h
  have h0 : ∫ x, x ∂ν = 0 := by linarith
  exact (integral_map hΔ.aemeasurable measurable_id.aestronglyMeasurable).symm.trans h0

/-- All black offspring counts occur in the actual local law. The
unmarked comb cell supplies degrees at least three. -/
theorem actualAlternatingOffspringLaw_typeZero_pos (k : ℕ) :
    0 < actualAlternatingOffspringLaw false {k} := by
  rw [actualAlternatingOffspringLaw_typeZero_atom]
  by_cases h : k < 2
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact original_zero_offspring_weight_pos
    · exact original_one_offspring_weight_pos
  · obtain ⟨A,B,hA,_,hB,_,hLow⟩ := ordinaryBlackDegree_exponential_lower
    let n := k - 2
    have hK : n + 3 = k + 1 := by dsimp [n]; omega
    have hSub : colorDegreeSet 0 (k + 1) ⊆ cutRootDegreeSet (k + 1) := by
      intro d hd
      exact ⟨hd.1,hd.2.2⟩
    rw [← cutRootDegreeMeasure_succ_atom,cutRootDegreeMeasure_atom]
    refine (ENNReal.mul_pos hA.ne' (pow_ne_zero n hB.ne')).trans_le ?_
    exact ((hLow n).trans_eq (congrArg (fun j => rootPatchMeasure (colorDegreeSet 0 j)) hK)).trans
      (measure_mono hSub)

/-- The actual displacement law at every type and degree is normalized. -/
theorem actualAlternatingDisplacementLaw_isProbability (b : Bool) (k : ℕ) :
    IsProbabilityMeasure (actualAlternatingDisplacementLaw b k) := by
  cases b with
  | true => change IsProbabilityMeasure (Measure.dirac (fun _ : Fin k => (0 : ℝ))); infer_instance
  | false =>
    let m := criticalTreeMeasure (Real.pi / 2)
    let μ := m.map ordinaryRootReadout
    let S := ordinaryRootOffspringCountSet k
    let p := μ S
    let D := ordinaryRootDisplacementVector k
    have hD : Measurable D := Measurable.of_eval fun i =>
      (measurable_ordinaryAngularOutgoingLabel (i.val+1)).comp measurable_ordinaryRootPatchReadout
    let A (r : OrdinaryRootForest) := (ordinaryRootBlackOrder r.1).length
    have hA : Measurable A := by
      apply WP.V5.BC.measurable_sigma_sections
      intro r
      change Measurable (fun _ => (ordinaryRootBlackOrder r).length)
      exact measurable_const
    have hp : actualAlternatingOffspringLaw false {k} = p :=
      Measure.map_apply hA (measurableSet_singleton k)
    have h0 : p ≠ 0 := (hp ▸ actualAlternatingOffspringLaw_typeZero_pos k).ne'
    let _ : IsProbabilityMeasure m :=
      CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
    let _ : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff measurable_ordinaryRootReadout.aemeasurable).mpr
        inferInstance
    constructor
    change ((p⁻¹ • μ.restrict S).map D) univ = 1
    rw [Measure.map_apply hD MeasurableSet.univ,preimage_univ,Measure.smul_apply,
      Measure.restrict_apply_univ,smul_eq_mul,ENNReal.inv_mul_cancel h0 (measure_ne_top μ S)]

private theorem alternateSpatialLaw_typeZero_mass_le_one (k : ℕ) :
    actualAlternatingDisplacementLaw false k univ ≤ 1 :=
  (actualAlternatingDisplacementLaw_isProbability false k).measure_univ.le

/-- The fixed-degree fifth moment and the original exponential offspring
tail prove finiteness of the actual size-biased physical label variance. -/
theorem actualBlackKestenLabelSecondMoment_ne_top : actualBlackKestenLabelSecondMoment ≠ ∞ := by
  obtain ⟨C,hC,hMom⟩ := actualAlternatingDisplacementLaw_marginal_fifthMoment
  rw [actualBlackKestenLabelSecondMoment_eq_spatialRank_sum]
  have hPoly : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ≥0∞) ^ 11) * rawOffspringWeight k) ≠ ∞ := by
    have h := cutRoot_rpow_moment_ne_top 11
    rw [cutRoot_degree_lintegral (fun K => ENNReal.ofReal ((K : ℝ) ^ (11 : ℝ)))] at h
    have hP (k : ℕ) :
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ (11 : ℝ)) =
          ((k + 1 : ℕ) : ℝ≥0∞) ^ 11 := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,
        ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    simpa only [hP] using h
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top,hC⟩) hPoly)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  let K : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)
  let ν := actualAlternatingDisplacementLaw false k
  have hMean (j : Fin k) : (∫⁻ x, ENNReal.ofReal (x j ^ 2) ∂ν) ≤ 1 + C * K ^ 10 := by
    let f (x : Fin k → ℝ) := ENNReal.ofReal (|x j| ^ 5)
    have hF : Measurable f := ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).abs.pow_const _)
    have hBound (x : Fin k → ℝ) : ENNReal.ofReal (x j ^ 2) ≤ 1 + f x := by
      have hSq : x j ^ 2 = |x j| ^ 2 := (sq_abs _).symm
      rw [hSq]
      by_cases hx : |x j| ≤ 1
      · have h₁ : |x j| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x j)]
        have h' : ENNReal.ofReal (|x j| ^ 2) ≤ 1 := by
          simpa using ENNReal.ofReal_le_ofReal h₁
        exact h'.trans le_self_add
      · have h₁ : |x j| ^ 2 ≤ |x j| ^ 5 := pow_le_pow_right₀ (le_of_not_ge hx) (by omega)
        exact (ENNReal.ofReal_le_ofReal h₁).trans le_add_self
    have hh := hMom false k j
    have hPow : Measurable (fun x : ℝ => ENNReal.ofReal (|x| ^ 5)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.abs.pow_const (5 : ℕ))
    rw [lintegral_map hPow (measurable_pi_apply j)] at hh
    refine (lintegral_mono hBound).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
    exact add_le_add (alternateSpatialLaw_typeZero_mass_le_one k) hh
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hMean j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  have hK : 1 ≤ K := by simp only [K,Nat.cast_add,Nat.cast_one]; exact le_add_self
  have hK10 : 1 ≤ K ^ 10 := one_le_pow₀ hK
  have hProd : (k : ℝ≥0∞) * (1 + C * K ^ 10) ≤ (1 + C) * K ^ 11 := calc
    _ ≤ K * ((1 + C) * K ^ 10) := by
      apply mul_le_mul'
      · change (k : ℝ≥0∞) ≤ (((k + 1 : ℕ) : ℝ≥0∞))
        exact Nat.cast_le.mpr (Nat.le_succ _)
      · rw [add_mul,one_mul]
        exact add_le_add hK10 le_rfl
    _ = _ := by
      rw [show K ^ 11 = K ^ 10 * K from pow_succ K 10]
      ac_rfl
  rw [actualAlternatingOffspringLaw_typeZero_atom]
  calc
    _ ≤ rawOffspringWeight k * ((1 + C) * K ^ 11) :=
      mul_le_mul_of_nonneg_left (hSum.trans hProd) bot_le
    _ = _ := by ac_rfl

end WP.V5.Brownian.BC.OrdinaryOffspring
