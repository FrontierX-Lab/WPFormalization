import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryLeafResidualTail

/-! Tightness of the actual joint bridge endpoint residual, for ordinary
angular trees conditioned on their original number of leaves. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common Common.Followup VertexRoot StarFactor WP.V5.Brownian.BC.Geometry

/-- The true red endpoint residual divided by the square root of the
original traversal length is tight under conditioning on the leaf count. -/
theorem originalOrdinaryMarked_leafResidual_conditioned_tight (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ leaves : ℕ in atTop, (ChildLaw.conditionedChild leaves).real
      {t | B ≤ |originalOrdinaryMarkedScaledRedResidual t|} ≤ ε := by
  obtain ⟨C, hC, hMass⟩ := originalOrdinaryMarked_leafResidual_linearBand_mass
  let μ := actualBCMarkedRedMean
  let b := NativeTVApplication.childTailConstant / 2
  have hμ : 0 < μ := actualBCMarkedRedMean_mem_unit.1
  have hb : 0 < b := half_pos NativeTVApplication.childTailConstant_pos
  have hDen := NativeTVApplication.ordinaryLeafMass_regularVariation.eventually
    (lt_mem_nhds (show b < NativeTVApplication.childTailConstant by
      dsimp [b]; linarith [NativeTVApplication.childTailConstant_pos]))
  have hNeg : Tendsto (fun B : ℝ => -B^2 / 4) atTop atBot := by
    have hPow : Tendsto (fun B : ℝ => B^2) atTop atTop := tendsto_pow_atTop (by decide)
    simpa only [Function.comp_def, neg_div] using
      tendsto_neg_atTop_atBot.comp (hPow.atTop_div_const (show (0 : ℝ) < 4 by norm_num))
  have hExp : Tendsto (fun B : ℝ => C / b * Real.exp (-B^2 / 4)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hNeg).const_mul (C / b)
  obtain ⟨B, hB, hCut⟩ : ∃ B : ℝ, 0 ≤ B ∧ C / b * Real.exp (-B^2 / 4) < ε / 2 :=
    (eventually_ge_atTop (0 : ℝ)).and (hExp.eventually (gt_mem_nhds (half_pos hε))) |>.exists
  refine ⟨B, hB, ?_⟩
  let T : Set FiniteTree := {t | B ≤ |originalOrdinaryMarkedScaledRedResidual t|}
  let A : Set FiniteTree := {t | ((ordinaryMarkedWordReadout t).length : ℝ) ≤
      (2 / μ) * (t.1.numLeaves : ℝ) ∧ t ∈ T}
  let E : Set FiniteTree := {t | μ / 2 ≤ |originalOrdinaryMarkedLeafProportion t - μ|}
  have hA : MeasurableSet A := by
    have hN : Measurable (fun t : FiniteTree => ((ordinaryMarkedWordReadout t).length : ℝ)) :=
      (measurable_of_countable (fun w : List (ℕ × ℕ) => (w.length : ℝ))).comp
        measurable_ordinaryMarkedWordReadout
    have hL : Measurable (fun t : FiniteTree => (t.1.numLeaves : ℝ)) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_nonrootLeaves
    exact (measurableSet_le hN (hL.const_mul _)).inter
      (measurableSet_le measurable_const measurable_originalOrdinaryMarkedScaledRedResidual.abs)
  have hCover : T ⊆ A ∪ E := by
    intro t ht
    by_cases h : ((ordinaryMarkedWordReadout t).length : ℝ) ≤ (2 / μ) * (t.1.numLeaves : ℝ)
    · exact Or.inl ⟨h, ht⟩
    · right
      have hlt := lt_of_not_ge h
      have hN : 0 < ((ordinaryMarkedWordReadout t).length : ℝ) := by
        exact lt_of_le_of_lt (by positivity) hlt
      have hmul := mul_lt_mul_of_pos_left hlt hμ
      have hcancel : μ * ((2 / μ) * (t.1.numLeaves : ℝ)) = 2 * (t.1.numLeaves : ℝ) := by
        field_simp [hμ.ne']
      rw [hcancel] at hmul
      have hRatio : originalOrdinaryMarkedLeafProportion t < μ / 2 := by
        unfold originalOrdinaryMarkedLeafProportion
        apply (div_lt_iff₀ hN).2
        linarith
      change μ / 2 ≤ |originalOrdinaryMarkedLeafProportion t - μ|
      exact (show μ / 2 ≤ -(originalOrdinaryMarkedLeafProportion t - μ) by linarith).trans
        (neg_le_abs _)
  have hE := (originalOrdinaryMarked_leafProportion_conditioned (μ / 2) (half_pos hμ)).eventually
    (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop 2, hDen, hE] with leaves hLeaves hDen hE
  let _ := ChildLaw.conditionedChild_probability leaves (by omega)
  let m := (leaves : ℝ)
  have hm : 0 < m := Nat.cast_pos.2 (by omega)
  let ρ := m^(-((3 : ℝ) / 2))
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hm _
  have hScale : Real.sqrt m / m^2 = ρ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hm]
    congr 1
    norm_num
  have hD : b * ρ ≤ (ordinaryLeafMass leaves).toReal :=
    (le_div_iff₀ hρ).1 hDen.le
  have hpos : 0 < (ordinaryLeafMass leaves).toReal := (mul_pos hb hρ).trans_le hD
  have hEq : A ∩ {t : FiniteTree | t.1.numLeaves = leaves} =
      {t | t.1.numLeaves = leaves ∧ ((ordinaryMarkedWordReadout t).length : ℝ) ≤
        (2 / μ) * (leaves : ℝ) ∧ t ∈ T} := by
    ext t
    constructor
    · rintro ⟨⟨hn, ht⟩, hL⟩
      have hLeaf : t.1.numLeaves = leaves := hL
      exact ⟨hL, by simpa only [hLeaf] using hn, ht⟩
    · rintro ⟨hL, hn, ht⟩
      exact ⟨⟨by simpa only [hL] using hn, ht⟩, hL⟩
  have hBand := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMass leaves hLeaves B hB)
  rw [ENNReal.toReal_ofReal (by positivity)] at hBand
  have hAmeasure : (ChildLaw.conditionedChild leaves).real A ≤ C / b * Real.exp (-B^2 / 4) := by
    rw [measureReal_def, ChildLaw.conditionedChild, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hA, hEq, ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_inv_mul]
    calc
      _ ≤ (C * Real.exp (-B^2 / 4) * Real.sqrt m / m^2) / (ordinaryLeafMass leaves).toReal :=
        div_le_div_of_nonneg_right hBand hpos.le
      _ ≤ (C * Real.exp (-B^2 / 4) * ρ) / (b * ρ) := by
        rw [mul_div_assoc, hScale]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hb hρ) hD
      _ = _ := by field_simp [hb.ne', hρ.ne']
  have hAE : (ChildLaw.conditionedChild leaves).real A +
      (ChildLaw.conditionedChild leaves).real E ≤ ε := by
    change (ChildLaw.conditionedChild leaves).real E < ε / 2 at hE
    linarith
  exact (measureReal_mono hCover).trans ((measureReal_union_le A E).trans hAE)

end WP.V5.Brownian.BC.OrdinaryOffspring
