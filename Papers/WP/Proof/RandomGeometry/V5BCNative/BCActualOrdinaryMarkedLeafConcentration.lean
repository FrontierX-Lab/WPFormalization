import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedGaussianDensity
import Mathlib.Probability.Moments.SubGaussian

/-! Concentration of the physical leaf total at a fixed original traversal length. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common WP.V5.Brownian.BC.Geometry

private theorem actualRedMark_mem_unit :
    ∀ᵐ m : ℕ × ℕ ∂actualBCMarkedOffspring, (m.2 : ℝ) ∈ Icc 0 1 := by
  filter_upwards [actualBCMarkedOffspring_ae_red_le_one] with m hm
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast hm⟩

private theorem actualRedMark_integrable : Integrable (fun m : ℕ × ℕ => (m.2 : ℝ))
    actualBCMarkedOffspring := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  exact Integrable.of_mem_Icc 0 1 (measurable_of_countable _).aemeasurable actualRedMark_mem_unit

/-- The expected physical leaf mark of an original ordinary vertex lies
strictly between zero and one. Both bounds use genuine angular atoms. -/
theorem actualBCMarkedRedMean_mem_unit :
    actualBCMarkedRedMean ∈ Ioo 0 1 := by
  let μ := actualBCMarkedOffspring
  let : IsProbabilityMeasure μ := actualBCMarkedOffspring_probability
  let r : ℕ × ℕ → ℝ := fun m => (m.2 : ℝ)
  have hr : Integrable r μ := actualRedMark_integrable
  have hOne : Integrable (fun m => (1 : ℝ) - r m) μ :=
    (integrable_const (1 : ℝ)).sub hr
  have hOneNonneg : 0 ≤ᵐ[μ] (fun m => (1 : ℝ) - r m) := by
    filter_upwards [actualRedMark_mem_unit] with m hm
    exact sub_nonneg.mpr hm.2
  have hpos : 0 < ∫ m, r m ∂μ := by
    have hNonneg : 0 ≤ r := fun m => Nat.cast_nonneg m.2
    apply (integral_pos_iff_support_of_nonneg hNonneg hr).2
    have hs : ({(0, 1)} : Set (ℕ × ℕ)) ⊆ Function.support r := by
      rw [singleton_subset_iff]
      norm_num [Function.mem_support, r]
    have hAtom : 0 < μ {(0, 1)} := by
      change 0 < actualBCMarkedOffspring {(0, 1)}
      rw [actualBCMarkedOffspring_atom]
      exact ordinaryMarkedOffspringWeight_zero_one_pos
    exact hAtom.trans_le (measure_mono hs)
  have hone : 0 < ∫ m, (1 : ℝ) - r m ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae hOneNonneg hOne).2
    have hs : ({(2, 0)} : Set (ℕ × ℕ)) ⊆ Function.support (fun m => (1 : ℝ) - r m) := by
      rw [singleton_subset_iff]
      norm_num [Function.mem_support, r]
    have hAtom : 0 < μ {(2, 0)} := by
      change 0 < actualBCMarkedOffspring {(2, 0)}
      rw [actualBCMarkedOffspring_atom]
      exact ordinaryMarkedOffspringWeight_two_zero_pos
    exact hAtom.trans_le (measure_mono hs)
  rw [integral_sub (integrable_const _) hr, integral_const, probReal_univ, one_smul] at hone
  exact ⟨hpos, sub_pos.mp hone⟩

private theorem actualMarkedWordLeafResidual_subgaussian (n : ℕ) :
    HasSubgaussianMGF
      (fun x : Fin n → ℕ × ℕ => (∑ i, ((x i).2 : ℝ)) - (n : ℝ) * actualBCMarkedRedMean)
      (∑ _ : Fin n, ((1 / 2 : ℝ≥0)^2))
      (Measure.pi fun _ : Fin n => actualBCMarkedOffspring) := by
  let μ := actualBCMarkedOffspring
  let : IsProbabilityMeasure μ := actualBCMarkedOffspring_probability
  let ν := Measure.pi fun _ : Fin n => μ
  let r : ℕ × ℕ → ℝ := fun m => (m.2 : ℝ)
  let X (i : Fin n) (x : Fin n → ℕ × ℕ) := r (x i)
  let β := actualBCMarkedRedMean
  let Y (i : Fin n) (x : Fin n → ℕ × ℕ) := r (x i) - β
  have hr : Measurable r := measurable_of_countable _
  have hIndep : iIndepFun Y ν :=
    iIndepFun_pi (X := fun _ => fun m => r m - β) (fun _ => (hr.sub_const β).aemeasurable)
  have hY (i : Fin n) : HasSubgaussianMGF (Y i) ((1 / 2 : ℝ≥0)^2) ν := by
    have he : MeasurePreserving (Function.eval i) ν μ :=
      measurePreserving_eval (μ := fun _ : Fin n => μ) i
    have hXi : Measurable (X i) := hr.comp he.measurable
    have hb : ∀ᵐ x ∂ν, X i x ∈ Icc (0 : ℝ) 1 :=
      he.quasiMeasurePreserving.ae actualRedMark_mem_unit
    have hE : (∫ x, X i x ∂ν) = β := by
      calc
        (∫ x, X i x ∂ν) = ∫ m, r m ∂(ν.map (Function.eval i)) :=
          (integral_map he.measurable.aemeasurable hr.aestronglyMeasurable).symm
        _ = β := by rw [he.map_eq]; rfl
    have h := hasSubgaussianMGF_of_mem_Icc hXi.aemeasurable hb
    rw [hE] at h
    simpa only [sub_zero, nnnorm_one] using h
  have hSum := HasSubgaussianMGF.sum_of_iIndepFun hIndep (s := Finset.univ)
    (fun i _ => hY i)
  apply hSum.congr
  apply Eventually.of_forall
  intro x
  simp [Y, r, β, Finset.sum_sub_distrib, nsmul_eq_mul]

private theorem actualMarkedWordLeafSubgaussianDenominator (n : ℕ) :
    2 * ((∑ _ : Fin n, ((1 / 2 : ℝ≥0)^2) : ℝ≥0) : ℝ) = (n : ℝ) / 2 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  ring

/-- The exact physical leaf total of the original product word has a
two-sided tail bound around its original mean. -/
theorem actualMarkedWord_leafResidual_abs_tail (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (Measure.pi fun _ : Fin n => actualBCMarkedOffspring).real
        {x | r ≤ |(∑ i, ((x i).2 : ℝ)) - (n : ℝ) * actualBCMarkedRedMean|} ≤
      2 * Real.exp (-2 * r^2 / (n : ℝ)) := by
  let μ := actualBCMarkedOffspring
  let : IsProbabilityMeasure μ := actualBCMarkedOffspring_probability
  let ν := Measure.pi fun _ : Fin n => μ
  let X (x : Fin n → ℕ × ℕ) := (∑ i, ((x i).2 : ℝ)) - (n : ℝ) * actualBCMarkedRedMean
  have hMgf : HasSubgaussianMGF X (∑ _ : Fin n, ((1 / 2 : ℝ≥0)^2)) ν :=
    actualMarkedWordLeafResidual_subgaussian n
  let A : Set (Fin n → ℕ × ℕ) := {x | r ≤ X x}
  let B : Set (Fin n → ℕ × ℕ) := {x | r ≤ -X x}
  have hSub : {x | r ≤ |X x|} ⊆ A ∪ B := by
    intro x hx
    change r ≤ |X x| at hx
    rcases le_total 0 (X x) with h | h
    · exact Or.inl (by rwa [abs_of_nonneg h] at hx)
    · exact Or.inr (by rwa [abs_of_nonpos h] at hx)
  have hExp : Real.exp (-r^2 /
      (2 * ((∑ _ : Fin n, ((1 / 2 : ℝ≥0)^2) : ℝ≥0) : ℝ))) =
      Real.exp (-2 * r^2 / (n : ℝ)) := by
    rw [actualMarkedWordLeafSubgaussianDenominator]
    congr 1
    ring
  have hU : ν.real A ≤ Real.exp (-2 * r^2 / (n : ℝ)) :=
    (hMgf.measure_ge_le hr).trans_eq hExp
  have hL : ν.real B ≤ Real.exp (-2 * r^2 / (n : ℝ)) :=
    (hMgf.neg.measure_ge_le hr).trans_eq hExp
  change ν.real {x | r ≤ |X x|} ≤ _
  have hM := (measureReal_mono (μ := ν) hSub).trans (measureReal_union_le A B)
  linarith

/-- In the original angular measure, the joint mass of a prescribed traversal
length and physical leaf count has the two-sided Hoeffding point bound
after the exact first-passage rotation factor is removed. -/
theorem originalOrdinaryMarked_length_leaves_hoeffding {n : ℕ} [NeZero n] (leaves : ℕ) :
    (n : ℝ) * (criticalTreeMeasure (Real.pi / 2)).real
        {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves} ≤
      Real.exp (-2 * ordinaryMarkedLeafResidual n leaves ^ 2 / (n : ℝ)) := by
  let μ := actualBCMarkedOffspring
  let : IsProbabilityMeasure μ := actualBCMarkedOffspring_probability
  let ν := Measure.pi fun _ : Fin n => μ
  let β := actualBCMarkedRedMean
  let X (x : Fin n → ℕ × ℕ) := (∑ i, ((x i).2 : ℝ)) - (n : ℝ) * β
  let d := ordinaryMarkedLeafResidual n leaves
  let B : Set (Fin n → ℕ × ℕ) :=
    {x | bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ i, (x i).2 = leaves}
  have hLaw : (n : ℝ) * (criticalTreeMeasure (Real.pi / 2)).real
      {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves} = ν.real B := by
    have h := congrArg ENNReal.toReal (originalOrdinaryCriticalTree_length_leaf_mass_mul
      (n := n) leaves)
    simpa only [MeasureTheory.measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast]
      using h
  have hMgf : HasSubgaussianMGF X (∑ _ : Fin n, ((1 / 2 : ℝ≥0)^2)) ν :=
    actualMarkedWordLeafResidual_subgaussian n
  have hDen := actualMarkedWordLeafSubgaussianDenominator n
  have hX (x : Fin n → ℕ × ℕ) (hx : x ∈ B) : X x = d := by
    have hm : ∑ i, (x i).2 = leaves := hx.2
    unfold X d β ordinaryMarkedLeafResidual
    rw [← Nat.cast_sum, hm]
  rw [hLaw]
  rcases le_total 0 d with hd | hd
  · have hTail := hMgf.measure_ge_le hd
    have hSub : B ⊆ {x | d ≤ X x} := fun x hx => (hX x hx).ge
    refine (measureReal_mono hSub).trans (hTail.trans_eq ?_)
    rw [hDen]
    congr 1
    ring
  · have hTail := hMgf.neg.measure_ge_le (neg_nonneg.mpr hd)
    have hSub : B ⊆ {x | -d ≤ (-X) x} := fun x hx => by
      change -d ≤ -X x
      rw [hX x hx]
    refine (measureReal_mono hSub).trans (hTail.trans_eq ?_)
    rw [hDen]
    congr 1
    ring

end WP.V5.Brownian.BC.OrdinaryOffspring
