import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.PiSystem

/-! Countable signed evaluations recover the intrinsic variation without a
separate measurability premise on either Jordan component. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.Probability

open Set MeasureTheory MeasurableSpace
open scoped symmDiff ENNReal

/-- Weak measurable signed evaluations extend from a generating pi-system
by finite signed additivity. -/
theorem measurable_signed_eval_of_isPiSystem {Ω X : Type*} [MeasurableSpace Ω] [m : MeasurableSpace X]
    (s : Ω → SignedMeasure X) (C : Set (Set X)) (hgen : m = generateFrom C) (hpi : IsPiSystem C)
    (huniv : Measurable (fun ω => s ω univ)) (hbase : ∀ U ∈ C, Measurable (fun ω => s ω U))
    (B : Set X) (hB : MeasurableSet B) : Measurable (fun ω => s ω B) := by
  induction B, hB using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simpa only [VectorMeasure.empty] using (measurable_const (a:=(0:ℝ)))
  | basic U hU => exact hbase U hU
  | compl U hU ih =>
    have he (ω : Ω) : s ω Uᶜ = s ω univ - s ω U := by
      rw [← union_compl_self U, (s ω).of_union (disjoint_compl_right) hU hU.compl]
      ring
    simp_rw [he]
    exact huniv.sub ih
  | iUnion U hdis hUm ih =>
    simp_rw [fun ω => (s ω).of_disjoint_iUnion hUm hdis]
    exact Measurable.tsum ih

private theorem positive_part_as_countable_sup {X : Type*} [m : MeasurableSpace X]
    (C : Set (Set X)) (hC : IsSetAlgebra C) (hgen : m = generateFrom C)
    (s : SignedMeasure X) (B : Set X) (hB : MeasurableSet B) :
    s.toJordanDecomposition.posPart.real B = ⨆ U : C, s (U.val ∩ B) := by
  let J := s.toJordanDecomposition
  let μ : Measure X := J.posPart + J.negPart
  have hDense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ hC hgen
  have hMB (U : C) : MeasurableSet (U.val ∩ B) := (hDense.measurable _ U.property).inter hB
  have hUB (U : C) : s (U.val ∩ B) ≤ J.posPart.real B := by
    rw [s.apply_eq_posPart_real_sub_negPart_real (hMB U)]
    exact (sub_le_self _ (measureReal_nonneg)).trans (measureReal_mono inter_subset_right)
  let : Nonempty C := ⟨⟨∅,hC.empty_mem⟩⟩
  have hbd : BddAbove (range (fun U : C => s (U.val ∩ B))) := ⟨_,forall_mem_range.mpr hUB⟩
  apply le_antisymm _ (ciSup_le hUB)
  obtain ⟨H,hH,hneg,hpos⟩ := J.mutuallySingular.symm
  let target := H ∩ B
  have hTarget : MeasurableSet target := hH.inter hB
  have hePos : J.posPart.real target = J.posPart.real B := by
    have hnull : J.posPart.real (B \ H) = 0 := by
      apply measureReal_mono_null (show B \ H ⊆ Hᶜ from sdiff_subset_compl B H)
      simp only [measureReal_def,hpos,ENNReal.toReal_zero]
    have hh := measureReal_inter_add_sdiff (μ:=J.posPart) (s:=B) hH
    simpa only [inter_comm B H,hnull,add_zero] using hh
  have heNeg : J.negPart.real target = 0 := by
    apply measureReal_mono_null (show target ⊆ H from inter_subset_left)
    simp only [measureReal_def,hneg,ENNReal.toReal_zero]
  have hExact : s target = J.posPart.real B := by
    rw [s.apply_eq_posPart_real_sub_negPart_real hTarget,hePos,heNeg,sub_zero]
  by_contra! hcontra
  let ε := J.posPart.real B - (⨆ U : C, s (U.val ∩ B))
  have hε : 0 < ε := sub_pos.mpr hcontra
  obtain ⟨U,hU,hUT⟩ := hDense.approx target hTarget (measure_ne_top _ _) ε hε
  let V := U ∩ B
  have hV : MeasurableSet V := hMB ⟨U,hU⟩
  have hDiff : target ∆ V ⊆ target ∆ U := by
    intro x hx
    simp only [target,V,Set.mem_symmDiff,Set.mem_inter_iff] at hx ⊢
    tauto
  have hSmall : μ.real (target ∆ V) < ε := by
    apply (measureReal_mono hDiff).trans_lt
    exact ENNReal.toReal_lt_of_lt_ofReal hUT
  have hP := abs_measureReal_sub_le_measureReal_symmDiff (μ:=J.posPart) hTarget.nullMeasurableSet hV.nullMeasurableSet
  have hN := abs_measureReal_sub_le_measureReal_symmDiff (μ:=J.negPart) hTarget.nullMeasurableSet hV.nullMeasurableSet
  have hLo : s target - s V ≤ μ.real (target ∆ V) := by
    rw [s.apply_eq_posPart_real_sub_negPart_real hTarget,s.apply_eq_posPart_real_sub_negPart_real hV,
      show μ.real (target ∆ V) = _ from measureReal_add_apply]
    linarith [le_abs_self (J.posPart.real target-J.posPart.real V),neg_le_abs (J.negPart.real target-J.negPart.real V)]
  have hSup : s V ≤ ⨆ U : C, s (U.val ∩ B) := le_ciSup hbd ⟨U,hU⟩
  dsimp [ε] at hSmall
  linarith

/-- The intrinsic absolute variation of a finite signed measurable family
is measurable when evaluated on any fixed horizon. -/
theorem measurable_signed_totalVariation_real {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [CountablyGenerated X] (s : Ω → SignedMeasure X)
    (hs : ∀ U, MeasurableSet U → Measurable (fun ω => s ω U)) (B : Set X) (hB : MeasurableSet B) :
    Measurable (fun ω => (s ω).totalVariation.real B) := by
  let C := generateSetAlgebra (range (natGeneratingSequence X))
  have hC : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have hgen : ‹MeasurableSpace X› = generateFrom C := by
    dsimp only [C]
    rw [generateFrom_generateSetAlgebra_eq,generateFrom_natGeneratingSequence]
  let : Countable C := (countable_generateSetAlgebra (countable_range _)).to_subtype
  have hBorel (U : C) : MeasurableSet (U.val ∩ B) := (hgen ▸ measurableSet_generateFrom U.property : MeasurableSet U.val).inter hB
  have hSup := Measurable.iSup (fun U : C => hs (U.val ∩ B) (hBorel U))
  have hEq (ω : Ω) : (s ω).totalVariation.real B = 2*(⨆ U : C, s ω (U.val ∩ B))-s ω B := by
    rw [←positive_part_as_countable_sup C hC hgen (s ω) B hB,SignedMeasure.totalVariation,measureReal_add_apply,
      (s ω).apply_eq_posPart_real_sub_negPart_real hB]
    ring
  simp_rw [hEq]
  exact (hSup.const_mul 2).sub (hs B hB)

/-- Both finite Jordan parts of a setwise-measurable signed family are
measurable as measure-valued maps, with no choice of Hahn sets on the base. -/
theorem measurable_signed_jordan_parts {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [CountablyGenerated X] (s : Ω → SignedMeasure X)
    (hs : ∀ U, MeasurableSet U → Measurable (fun ω => s ω U)) :
    Measurable (fun ω => (s ω).toJordanDecomposition.posPart) ∧
      Measurable (fun ω => (s ω).toJordanDecomposition.negPart) := by
  constructor
  · apply Measure.measurable_of_measurable_coe
    intro B hB
    have h := ((measurable_signed_totalVariation_real s hs B hB).add (hs B hB)).div_const 2
    have he (ω : Ω) : (s ω).toJordanDecomposition.posPart B =
        ENNReal.ofReal (((s ω).totalVariation.real B + s ω B)/2) := by
      rw [SignedMeasure.totalVariation,measureReal_add_apply,(s ω).apply_eq_posPart_real_sub_negPart_real hB]
      rw [show ((s ω).toJordanDecomposition.posPart.real B+(s ω).toJordanDecomposition.negPart.real B+
        ((s ω).toJordanDecomposition.posPart.real B-(s ω).toJordanDecomposition.negPart.real B))/2 =
          (s ω).toJordanDecomposition.posPart.real B by ring]
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    simp_rw [he]
    exact ENNReal.measurable_ofReal.comp h
  · apply Measure.measurable_of_measurable_coe
    intro B hB
    have h := ((measurable_signed_totalVariation_real s hs B hB).sub (hs B hB)).div_const 2
    have he (ω : Ω) : (s ω).toJordanDecomposition.negPart B =
        ENNReal.ofReal (((s ω).totalVariation.real B - s ω B)/2) := by
      rw [SignedMeasure.totalVariation,measureReal_add_apply,(s ω).apply_eq_posPart_real_sub_negPart_real hB]
      rw [show ((s ω).toJordanDecomposition.posPart.real B+(s ω).toJordanDecomposition.negPart.real B-
        ((s ω).toJordanDecomposition.posPart.real B-(s ω).toJordanDecomposition.negPart.real B))/2 =
          (s ω).toJordanDecomposition.negPart.real B by ring]
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    simp_rw [he]
    exact ENNReal.measurable_ofReal.comp h

end WP.Probability
