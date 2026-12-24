import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeBlockLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedLeafProportion

/-! The original marked preorder has uniformly concentrated red prefixes
under conditioning on its true physical leaf count. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot WP.V5.Brownian.BC.Geometry

/-- The actual red count strictly before the specified preorder index. -/
def ordinaryMarkedRedPrefix (w : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  ((w.take i).map Prod.snd).sum

/-- The red-prefix discrepancy from the unconditional mark mean. -/
def ordinaryMarkedRedPrefixResidual (w : List (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (ordinaryMarkedRedPrefix w i : ℝ) - (i : ℝ) * actualBCMarkedRedMean

private theorem ordinaryMarkedRedPrefix_ofFn_partition (m k : ℕ)
    (x : Fin (m + k) → ℕ × ℕ) :
    ordinaryMarkedRedPrefix (List.ofFn x) m =
      ∑ i : Fin m, ((actualMarkedWordPartition m k x).1 i).2 := by
  have h : (List.ofFn x).take m = List.ofFn (fun i : Fin m => x (i.castAdd k)) := by
    simp only [List.ofFn_add, List.take_append, List.length_ofFn, Nat.sub_self,
      List.take_zero, List.append_nil]
    rw [List.take_of_length_le (by simp)]
    rfl
  rw [ordinaryMarkedRedPrefix, h, List.map_ofFn, List.sum_ofFn]
  rfl

/-- For each consecutive prefix of the actual product word, the original
red marks retain their product Hoeffding tail. -/
theorem actualMarkedWord_redPrefixResidual_abs_tail (m k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (actualMarkedWordProbability (m + k)).real
      {x | r ≤ |ordinaryMarkedRedPrefixResidual (List.ofFn x) m|} ≤
      2 * Real.exp (-2 * r^2 / (m : ℝ)) := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  let B : Set (Fin m → ℕ × ℕ) :=
    {x | r ≤ |(∑ i, ((x i).2 : ℝ)) - (m : ℝ) * actualBCMarkedRedMean|}
  have hB : MeasurableSet B := B.to_countable.measurableSet
  let f := fun x => (actualMarkedWordPartition m k x).1
  have hf : MeasurePreserving f (actualMarkedWordProbability (m + k))
      (actualMarkedWordProbability m) :=
    measurePreserving_fst.comp (measurePreserving_actualMarkedWordPartition m k)
  have hEq : f ⁻¹' B = {x | r ≤ |ordinaryMarkedRedPrefixResidual (List.ofFn x) m|} := by
    ext x
    change (r ≤ |(∑ i, (((f x) i).2 : ℝ)) - (m : ℝ) * actualBCMarkedRedMean|) ↔ _
    rw [mem_ofPred_eq, ordinaryMarkedRedPrefixResidual, ordinaryMarkedRedPrefix_ofFn_partition,
      Nat.cast_sum]
  rw [← hEq, measureReal_def, hf.measure_preimage hB.nullMeasurableSet, ← measureReal_def]
  exact actualMarkedWord_leafResidual_abs_tail m r hr

/-- The angular mass of a marked-prefix deviation at fixed length and
fixed original leaf count is bounded by its unrestricted product tail. -/
theorem originalOrdinaryMarked_length_leaves_redPrefix_hoeffding
    (m k leaves : ℕ) [NeZero (m + k)] (r : ℝ) (hr : 0 ≤ r) :
    (criticalTreeMeasure (Real.pi / 2)).real
      {t | t.1.numLeaves = leaves ∧ (ordinaryMarkedWordReadout t).length = m + k ∧
        r ≤ |ordinaryMarkedRedPrefixResidual (ordinaryMarkedWordReadout t) m|} ≤
      2 * Real.exp (-2 * r^2 / (m : ℝ)) := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let L : Set FiniteTree := {t | t.1.numLeaves = leaves}
  let N : Set (List (ℕ × ℕ)) := {w | w.length = m + k}
  let B : Set (List (ℕ × ℕ)) := {w | r ≤ |ordinaryMarkedRedPrefixResidual w m|}
  let R : Set (List (ℕ × ℕ)) := {w | (w.map Prod.snd).sum = leaves}
  let ν := actualMarkedWordProbability (m + k)
  let F := ordinaryMarkedFirstPassage (m + k) leaves
  let word := ordinaryMarkedWordReadout
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have hN : MeasurableSet N := N.to_countable.measurableSet
  have hWord : Measurable word := measurable_ordinaryMarkedWordReadout
  have hMap : ((μ.restrict L).restrict (word ⁻¹' N)).map word =
      originalOrdinaryMarkedWordLaw.restrict (N ∩ R) := by
    rw [← Measure.restrict_map hWord hN]
    change ((μ.restrict {t | t.1.numLeaves = leaves}).map ordinaryMarkedWordReadout).restrict N = _
    rw [originalOrdinaryCriticalTree_map_markedWord_restrict_leaves, Measure.restrict_restrict hN]
    rfl
  have hMapB := congrArg (fun z : Measure (List (ℕ × ℕ)) => z B) hMap
  have hLaw : originalOrdinaryMarkedWordLaw.restrict (N ∩ R) = (ν.restrict F).map List.ofFn :=
    originalOrdinaryMarkedWordLaw_restrict_length_leaves (n := m + k) leaves
  rw [hLaw, Measure.map_apply hWord hB, Measure.restrict_apply (hWord hB),
    Measure.restrict_apply ((hWord hB).inter (hWord hN)),
    Measure.map_apply (measurable_of_countable _) hB,
    Measure.restrict_apply ((measurable_of_countable _) hB)] at hMapB
  change μ ((word ⁻¹' B ∩ word ⁻¹' N) ∩ L) = ν ((List.ofFn ⁻¹' B) ∩ F) at hMapB
  have hEq : {t | t.1.numLeaves = leaves ∧ (word t).length = m + k ∧
      r ≤ |ordinaryMarkedRedPrefixResidual (word t) m|} =
      (word ⁻¹' B ∩ word ⁻¹' N) ∩ L := by
    ext t
    change (_ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ _)
    tauto
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  rw [measureReal_def, hEq, hMapB]
  exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono inter_subset_left)).trans
    (actualMarkedWord_redPrefixResidual_abs_tail m k r hr)

/-- The original angular mass of any large red-prefix residual in a
linear range of exploration lengths has an exponentially small bound. -/
theorem originalOrdinaryMarked_redPrefix_linearBand_mass (K leaves : ℕ) (hK : 0 < K)
    (hLeaves : 0 < leaves) (ε : ℝ) (hε : 0 < ε) :
    criticalTreeMeasure (Real.pi / 2)
      {t | t.1.numLeaves = leaves ∧ (ordinaryMarkedWordReadout t).length ≤ K * leaves ∧
        ∃ i ≤ (ordinaryMarkedWordReadout t).length,
          ε * (leaves : ℝ) ≤ |ordinaryMarkedRedPrefixResidual (ordinaryMarkedWordReadout t) i|} ≤
      ENNReal.ofReal (2 * ((K : ℝ) + 1)^2 * (leaves : ℝ)^2 *
        Real.exp (-(2 * ε^2 / (K : ℝ)) * (leaves : ℝ))) := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let : IsProbabilityMeasure μ :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let M := K * leaves + 1
  let r := ε * (leaves : ℝ)
  let c := 2 * ε^2 / (K : ℝ)
  let w := ordinaryMarkedWordReadout
  let A (a b : Fin M) : Set FiniteTree := {t | t.1.numLeaves = leaves ∧
    (w t).length = a.val + b.val ∧ r ≤ |ordinaryMarkedRedPrefixResidual (w t) a.val|}
  let E : Set FiniteTree := {t | t.1.numLeaves = leaves ∧ (w t).length ≤ K * leaves ∧
    ∃ i ≤ (w t).length, r ≤ |ordinaryMarkedRedPrefixResidual (w t) i|}
  let β := 2 * Real.exp (-c * (leaves : ℝ))
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hN : 0 < (leaves : ℝ) := Nat.cast_pos.mpr hLeaves
  have hKR : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hr : 0 < r := mul_pos hε hN
  have hc : 0 < c := by dsimp [c]; positivity
  have hCover : E ⊆ ⋃ a : Fin M, ⋃ b : Fin M, A a b := by
    intro t ht
    obtain ⟨hT, hLen, i, hi, hI⟩ := ht
    have ha : i < M := by dsimp [M]; omega
    have hb : (w t).length - i < M := by dsimp [M]; omega
    exact mem_iUnion.mpr ⟨⟨i, ha⟩, mem_iUnion.mpr ⟨⟨(w t).length - i, hb⟩,
      hT, by dsimp; omega, hI⟩⟩
  have hPoint (a b : Fin M) : μ (A a b) ≤ ENNReal.ofReal β := by
    by_cases ha : a.val = 0
    · have hEmpty : A a b = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have hI := ht.2.2
        rw [ha] at hI
        have hI' : r ≤ 0 := by
          simpa [ordinaryMarkedRedPrefixResidual, ordinaryMarkedRedPrefix] using hI
        exact (not_le_of_gt hr) hI'
      rw [hEmpty, measure_empty]
      exact zero_le
    · have ha' : 0 < a.val := Nat.pos_of_ne_zero ha
      have haR : 0 < (a.val : ℝ) := Nat.cast_pos.mpr ha'
      have hAn : a.val ≤ K * leaves := by have h := a.isLt; dsimp [M] at h; omega
      have hAR : (a.val : ℝ) ≤ (K : ℝ) * (leaves : ℝ) := by exact_mod_cast hAn
      let : NeZero (a.val + b.val) := ⟨by omega⟩
      have hRaw := originalOrdinaryMarked_length_leaves_redPrefix_hoeffding
        a.val b.val leaves r hr.le
      have hExp : Real.exp (-2 * r^2 / (a.val : ℝ)) ≤ Real.exp (-c * (leaves : ℝ)) := by
        apply Real.exp_le_exp.mpr
        apply (div_le_iff₀ haR).mpr
        have hMul := mul_le_mul_of_nonneg_left hAR (show 0 ≤ c * (leaves : ℝ) by positivity)
        have hE : (c * (leaves : ℝ)) * ((K : ℝ) * (leaves : ℝ)) = 2 * r^2 := by
          dsimp [c, r]
          field_simp [hKR.ne']
        rw [hE] at hMul
        linarith only [hMul]
      apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hβ).2
      exact hRaw.trans (mul_le_mul_of_nonneg_left hExp (by norm_num))
  have hMass : μ E ≤ ENNReal.ofReal ((M : ℝ)^2 * β) := by
    calc
      μ E ≤ ∑' a : Fin M, ∑' b : Fin M, μ (A a b) :=
        (measure_mono hCover).trans ((measure_iUnion_le _).trans
          (ENNReal.tsum_le_tsum (fun _ => measure_iUnion_le _)))
      _ ≤ ∑' _ : Fin M, ∑' _ : Fin M, ENNReal.ofReal β :=
        ENNReal.tsum_le_tsum (fun a => ENNReal.tsum_le_tsum (hPoint a))
      _ = ENNReal.ofReal ((M : ℝ)^2 * β) := by
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring
  have hMN : (M : ℝ) ≤ ((K : ℝ) + 1) * (leaves : ℝ) := by
    have h : M ≤ (K + 1) * leaves := by
      dsimp [M]
      rw [Nat.add_mul, one_mul]
      omega
    exact_mod_cast h
  have hSquare : (M : ℝ)^2 ≤ (((K : ℝ) + 1) * (leaves : ℝ))^2 :=
    (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mpr hMN
  apply hMass.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    (M : ℝ)^2 * β ≤ (((K : ℝ) + 1) * (leaves : ℝ))^2 * β :=
      mul_le_mul_of_nonneg_right hSquare hβ
    _ = _ := by dsimp [β, c]; ring

/-- A linear-size cutoff preserves the uniform red-prefix law of large
numbers under the genuine physical-leaf conditioning. -/
theorem originalOrdinaryMarked_redPrefixResidual_linearBand_conditioned (K : ℕ) (hK : 0 < K)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun leaves : ℕ => (ChildLaw.conditionedChild leaves).real
      {t | (ordinaryMarkedWordReadout t).length ≤ K * leaves ∧
        ∃ i ≤ (ordinaryMarkedWordReadout t).length,
          ε * (leaves : ℝ) ≤ |ordinaryMarkedRedPrefixResidual (ordinaryMarkedWordReadout t) i|})
      atTop (𝓝 0) := by
  let c := 2 * ε^2 / (K : ℝ)
  let b := NativeTVApplication.childTailConstant / 2
  let C := 2 * ((K : ℝ) + 1)^2
  have hc : 0 < c := by
    dsimp [c]
    have hKR : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
    positivity
  have hb : 0 < b := half_pos NativeTVApplication.childTailConstant_pos
  have hDen := NativeTVApplication.ordinaryLeafMass_regularVariation.eventually
    (lt_mem_nhds (show b < NativeTVApplication.childTailConstant by
      dsimp [b]; linarith [NativeTVApplication.childTailConstant_pos]))
  let A (leaves : ℕ) : Set FiniteTree := {t | (ordinaryMarkedWordReadout t).length ≤ K * leaves ∧
    ∃ i ≤ (ordinaryMarkedWordReadout t).length,
      ε * (leaves : ℝ) ≤ |ordinaryMarkedRedPrefixResidual (ordinaryMarkedWordReadout t) i|}
  have hA (leaves : ℕ) : MeasurableSet (A leaves) :=
    measurable_ordinaryMarkedWordReadout
      (Set.to_countable {w : List (ℕ × ℕ) | w.length ≤ K * leaves ∧
        ∃ i ≤ w.length, ε * (leaves : ℝ) ≤ |ordinaryMarkedRedPrefixResidual w i|}).measurableSet
  change Tendsto (fun leaves : ℕ => (ChildLaw.conditionedChild leaves).real (A leaves)) atTop (𝓝 0)
  have hAbove : Tendsto (fun leaves : ℕ => (C / b) *
      ((leaves : ℝ)^((7 : ℝ) / 2) * Real.exp (-c * (leaves : ℝ)))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((7 : ℝ) / 2) c hc).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C / b)
    simpa only [Function.comp_apply, mul_zero] using h
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hAbove
  filter_upwards [eventually_gt_atTop (0 : ℕ), hDen] with leaves hLeaves hDen
  let n := (leaves : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr hLeaves
  have hP : 0 < n ^ (-((3 : ℝ) / 2)) := Real.rpow_pos_of_pos hn _
  have hD : b * n^(-((3 : ℝ) / 2)) ≤ (ordinaryLeafMass leaves).toReal :=
    (le_div_iff₀ hP).1 hDen.le
  have hPos : 0 < (ordinaryLeafMass leaves).toReal := (mul_pos hb hP).trans_le hD
  have hMeasure := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (originalOrdinaryMarked_redPrefix_linearBand_mass K leaves hK hLeaves ε hε)
  rw [ENNReal.toReal_ofReal (by positivity)] at hMeasure
  have hB : A leaves ∩ {t : FiniteTree | t.1.numLeaves = leaves} =
      {t | t.1.numLeaves = leaves ∧ (ordinaryMarkedWordReadout t).length ≤ K * leaves ∧
        ∃ i ≤ (ordinaryMarkedWordReadout t).length,
          ε * (leaves : ℝ) ≤ |ordinaryMarkedRedPrefixResidual (ordinaryMarkedWordReadout t) i|} :=
    inter_comm _ _
  rw [measureReal_def, ChildLaw.conditionedChild, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hA leaves), hB, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← div_eq_inv_mul]
  have hPoly : n^2 / n^(-((3 : ℝ) / 2)) = n^((7 : ℝ) / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hn]
    congr 1
    norm_num
  calc
    _ ≤ (C * n^2 * Real.exp (-c * n)) / (ordinaryLeafMass leaves).toReal :=
      div_le_div_of_nonneg_right hMeasure hPos.le
    _ ≤ (C * n^2 * Real.exp (-c * n)) / (b * n^(-((3 : ℝ) / 2))) :=
      div_le_div_of_nonneg_left (by dsimp [C]; positivity) (mul_pos hb hP) hD
    _ = _ := by rw [← hPoly]; ring

private theorem ordinaryMarkedRedPrefix_ratio_error_le (w : List (ℕ × ℕ)) (i N K : ℕ)
    (hi : i ≤ w.length) (hL : w.length ≤ K * N) (hN : 0 < N) (hW : 0 < w.length) :
    |(ordinaryMarkedRedPrefix w i : ℝ) / N - (i : ℝ) / w.length| ≤
      |ordinaryMarkedRedPrefixResidual w i| / N +
        (K : ℝ) * |(N : ℝ) / w.length - actualBCMarkedRedMean| := by
  let a := actualBCMarkedRedMean
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw : 0 < (w.length : ℝ) := Nat.cast_pos.mpr hW
  have hiK : (i : ℝ) ≤ (K : ℝ) * (N : ℝ) := by exact_mod_cast hi.trans hL
  have hRat : (i : ℝ) / N ≤ K := by
    exact (div_le_iff₀ hn).mpr hiK
  have hi₀ : 0 ≤ (i : ℝ) / N := by positivity
  have hEq : (ordinaryMarkedRedPrefix w i : ℝ) / N - (i : ℝ) / w.length =
      ordinaryMarkedRedPrefixResidual w i / N -
        (i : ℝ) / N * ((N : ℝ) / w.length - a) := by
    unfold ordinaryMarkedRedPrefixResidual a
    field_simp [hn.ne', hw.ne']
    ring
  rw [hEq, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_div, abs_of_pos hn, abs_mul, abs_of_nonneg hi₀]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hRat (abs_nonneg _))

/-- Uniformly in the original preorder grid, its true physical red-leaf
clock has vanishing error from the linear ordinary traversal clock. -/
theorem originalOrdinaryMarked_redPrefix_ratio_conditioned (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun leaves : ℕ => (ChildLaw.conditionedChild leaves).real
      {t | ∃ i ≤ (ordinaryMarkedWordReadout t).length,
        ε ≤ |(ordinaryMarkedRedPrefix (ordinaryMarkedWordReadout t) i : ℝ) / leaves -
          (i : ℝ) / (ordinaryMarkedWordReadout t).length|})
      atTop (𝓝 0) := by
  let a := actualBCMarkedRedMean
  have ha : 0 < a := actualBCMarkedRedMean_mem_unit.1
  obtain ⟨K, hK⟩ := exists_nat_ge (2 / a)
  have hKR : 0 < (K : ℝ) := lt_of_lt_of_le (by positivity) hK
  have hK' : 0 < K := Nat.cast_pos.mp hKR
  let δ := min (a / 2) (ε / (2 * K))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let P : Set FiniteTree := {t | δ ≤ |originalOrdinaryMarkedLeafProportion t - a|}
  let A (leaves : ℕ) : Set FiniteTree := {t | (ordinaryMarkedWordReadout t).length ≤ K * leaves ∧
    ∃ i ≤ (ordinaryMarkedWordReadout t).length,
      (ε / 2) * (leaves : ℝ) ≤ |ordinaryMarkedRedPrefixResidual (ordinaryMarkedWordReadout t) i|}
  let E (leaves : ℕ) : Set FiniteTree := {t | ∃ i ≤ (ordinaryMarkedWordReadout t).length,
    ε ≤ |(ordinaryMarkedRedPrefix (ordinaryMarkedWordReadout t) i : ℝ) / leaves -
      (i : ℝ) / (ordinaryMarkedWordReadout t).length|}
  have hP := originalOrdinaryMarked_leafProportion_conditioned δ hδ
  have hA := originalOrdinaryMarked_redPrefixResidual_linearBand_conditioned K hK' (ε / 2)
    (half_pos hε)
  change Tendsto (fun leaves : ℕ => (ChildLaw.conditionedChild leaves).real (E leaves)) atTop (𝓝 0)
  have hSum : Tendsto (fun leaves : ℕ => (ChildLaw.conditionedChild leaves).real (A leaves) +
      (ChildLaw.conditionedChild leaves).real P) atTop (𝓝 0) := by
    simpa only [add_zero] using hA.add hP
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hSum
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with leaves hLeaves
  let ν := ChildLaw.conditionedChild leaves
  let : IsProbabilityMeasure ν := ChildLaw.conditionedChild_probability leaves hLeaves
  have hLeaf : ∀ᵐ t ∂ν, t.1.numLeaves = leaves := by
    unfold ν ChildLaw.conditionedChild
    exact Measure.ae_smul_measure (ae_restrict_mem (ChildLaw.measurableSet_childSize leaves)) _
  have hCover : E leaves ≤ᵐ[ν] A leaves ∪ P := by
    filter_upwards [hLeaf] with t hLeaf ht
    by_cases hBad : t ∈ P
    · exact Or.inr hBad
    apply Or.inl
    have hErr : |originalOrdinaryMarkedLeafProportion t - a| < δ := lt_of_not_ge hBad
    let w := ordinaryMarkedWordReadout t
    have hw : 0 < w.length := by
      by_contra! hn
      obtain ⟨i, hi, hs⟩ := ht
      have hw₀ : w.length = 0 := by omega
      have hi₀ : i = 0 := by change i ≤ w.length at hi; omega
      have hZero : (ordinaryMarkedRedPrefix w i : ℝ) / leaves - (i : ℝ) / w.length = 0 := by
        simp [hi₀, ordinaryMarkedRedPrefix]
      change ε ≤ |(ordinaryMarkedRedPrefix w i : ℝ) / leaves - (i : ℝ) / w.length| at hs
      rw [hZero, abs_zero] at hs
      exact (not_le_of_gt hε) hs
    have hwR : 0 < (w.length : ℝ) := Nat.cast_pos.mpr hw
    have hAhalf : a / 2 < (leaves : ℝ) / w.length := by
      change |(t.1.numLeaves : ℝ) / w.length - a| < δ at hErr
      rw [hLeaf] at hErr
      have h := (abs_lt.mp (hErr.trans_le (min_le_left _ _))).1
      linarith only [h]
    have hL : w.length ≤ K * leaves := by
      have hM := (lt_div_iff₀ hwR).mp hAhalf
      have hC : (w.length : ℝ) < (2 / a) * (leaves : ℝ) := by
        rw [show (2 / a) * (leaves : ℝ) = (leaves : ℝ) / (a / 2) by field_simp [ha.ne']]
        exact (lt_div_iff₀ (half_pos ha)).mpr (by linarith only [hM])
      exact_mod_cast hC.le.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
    obtain ⟨i, hi, hs⟩ := ht
    refine ⟨hL, i, hi, ?_⟩
    have hBound := ordinaryMarkedRedPrefix_ratio_error_le w i leaves K hi hL hLeaves hw
    change |(t.1.numLeaves : ℝ) / w.length - a| < δ at hErr
    rw [hLeaf] at hErr
    have hKsmall := mul_lt_mul_of_pos_left (hErr.trans_le (min_le_right _ _)) hKR
    have hKCancel : (K : ℝ) * (ε / (2 * (K : ℝ))) = ε / 2 := by field_simp [hKR.ne']
    rw [hKCancel] at hKsmall
    have hN : 0 < (leaves : ℝ) := Nat.cast_pos.mpr hLeaves
    apply (le_div_iff₀ hN).mp
    change ε ≤ |(ordinaryMarkedRedPrefix w i : ℝ) / leaves - (i : ℝ) / w.length| at hs
    linarith only [hs, hBound, hKsmall]
  change ν.real (E leaves) ≤ ν.real (A leaves) + ν.real P
  exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hCover)).trans (measureReal_union_le _ _)

end WP.V5.Brownian.BC.OrdinaryOffspring
