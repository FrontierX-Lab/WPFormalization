import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeRerootLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyPublishedReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyChainLimit

/-! On the original normalized finite snake, the distance from the label
minimum to a uniform mark has the law of the negative minimum label. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC

private theorem abs_labelDifference_le_circleLabelCost (z : C(ℝ, ℝ)) (s t : I) :
    |z (s : ℝ) - z (t : ℝ)| ≤ circleLabelCost 1 z s t := by
  let A := uIcc (s : ℝ) (t : ℝ)
  let B := Icc 0 (min (s : ℝ) (t : ℝ)) ∪ Icc (max (s : ℝ) (t : ℝ)) 1
  have hs : (s : ℝ) ∈ B := by
    rcases le_total (s : ℝ) (t : ℝ) with h | h
    · exact Or.inl ⟨s.property.1, le_min le_rfl h⟩
    · exact Or.inr ⟨max_le le_rfl h, s.property.2⟩
  have ht : (t : ℝ) ∈ B := by
    rcases le_total (s : ℝ) (t : ℝ) with h | h
    · exact Or.inr ⟨max_le h le_rfl, t.property.2⟩
    · exact Or.inl ⟨t.property.1, le_min h le_rfl⟩
  have hA : BddBelow ((z : ℝ → ℝ) '' A) := (isCompact_uIcc.image z.continuous).bddBelow
  have hB : BddBelow ((z : ℝ → ℝ) '' B) :=
    ((isCompact_Icc.union isCompact_Icc).image z.continuous).bddBelow
  have hMₛ := max_le (csInf_le hA ⟨s, left_mem_uIcc, rfl⟩) (csInf_le hB ⟨s, hs, rfl⟩)
  have hMₜ := max_le (csInf_le hA ⟨t, right_mem_uIcc, rfl⟩) (csInf_le hB ⟨t, ht, rfl⟩)
  change |z (s : ℝ) - z (t : ℝ)| ≤ z (s : ℝ) + z (t : ℝ) -
    2 * max (sInf ((z : ℝ → ℝ) '' A)) (sInf ((z : ℝ → ℝ) '' B))
  rw [abs_le]
  constructor
  · linarith only [hMₛ]
  · linarith only [hMₜ]

/-- From the global label minimum the original Brownian-map chain
distance is exactly the corresponding label difference. -/
theorem originalFiniteSnake_chainDistance_firstMinimum (e z : C(ℝ, ℝ))
    (he : ∀ s t : I, finiteTreeSame 1 e s t → z s = z t) (t : I) :
    (chainEDistance (finiteTreeSame 1 e) (finiteCost 1 z)
      (originalContourLabelFirstMinimum z) t).toReal =
        z (t : ℝ) - z (originalContourLabelFirstMinimum z : ℝ) := by
  let D (s t : I) := |z (s : ℝ) - z (t : ℝ)|
  have hUpper (s t : I) : D s t ≤ 1 * circleLabelCost 1 z s t := by
    simpa only [one_mul] using abs_labelDifference_le_circleLabelCost z s t
  have hIdent (s t : I) (h : finiteTreeSame 1 e s t) : D s t = 0 := by
    unfold D
    rw [he s t h, sub_self, abs_zero]
  have hChain := original_proxy_le_scaled_finite_chainEDistance 1 1 zero_lt_one e z D
    (fun _ _ => abs_nonneg _) (fun _ => by simp [D]) (fun _ _ => abs_sub_comm _ _)
    (fun _ _ _ => abs_sub_le _ _ _) hIdent hUpper
  have h := (original_proxy_and_finite_chain_at_label_minimum
    1 1 zero_lt_one e z z.continuous D (fun _ _ => by rw [one_mul]) hUpper hChain
    (originalContourLabelFirstMinimum z) t (originalContourLabelFirstMinimum_min z)).2
  simpa only [one_mul] using h

def minimumLabelValue (z : C(ℝ, ℝ)) : ℝ :=
  z (originalContourLabelFirstMinimum z : ℝ)

theorem measurable_minimumLabelValue : Measurable minimumLabelValue :=
  (show Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) by fun_prop).measurable.comp
    (measurable_id.prodMk (continuous_subtype_val.measurable.comp
      measurable_originalContourLabelFirstMinimum))

private theorem minimumLabelValue_recode (r : I) (z : C(ℝ, ℝ)) (hz : z 1 = z 0) :
    minimumLabelValue (recodeUnitContourLabels r z) = minimumLabelValue z - z (r : ℝ) := by
  let m := originalContourLabelFirstMinimum z
  let z' := recodeUnitContourLabels r z
  let m' := originalContourLabelFirstMinimum z'
  have hRead (t : I) : z' t = z (finiteContourRotate r t) - z r := by
    rw [recodeUnitContourLabels_apply_mem r t z hz, rotatedUnitContourLabels_apply]
    rfl
  change z' m' = z m - z r
  refine le_antisymm ?_ ?_
  · let u := finiteContourRotate (finiteContourRotationComplement r) m
    have hComp : finiteContourRotationComplement (finiteContourRotationComplement r) = r := by
      apply Subtype.ext
      change 1 - (1 - (r : ℝ)) = _
      ring
    have hWrap := finiteContourRotate_complement (finiteContourRotationComplement r) m
    rw [hComp] at hWrap
    have h := originalContourLabelFirstMinimum_min z' (u : ℝ) u.property
    change z' m' ≤ z' u at h
    rw [hRead u, show finiteContourRotate r u = if m = 0 then 1 else m from hWrap] at h
    by_cases hm : m = 0
    · have hz' : z (1 : I) = z (0 : I) := hz
      simpa only [hm, ite_true, hz'] using h
    · simpa only [hm, ite_false] using h
  · rw [hRead]
    exact sub_le_sub_right
      (originalContourLabelFirstMinimum_min z _ (finiteContourRotate r m').property) _

private abbrev SnakePaths := C(ℝ, ℝ) × C(ℝ, ℝ)

def originalMinimumRootDistance (p : SnakePaths × I) : ℝ :=
  (chainEDistance (finiteTreeSame 1 p.1.1) (finiteCost 1 p.1.2)
    (originalContourLabelFirstMinimum p.1.2) p.2).toReal

/-- The exact one-point scalar on the minimum-rooted side, before
applying the independent Brownian-sphere comparison to two uniform marks. -/
theorem normalizedFiniteSnakeLaw_minimumRootDistance_law :
    (normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)).map
        originalMinimumRootDistance =
      normalizedFiniteSnakeLaw.toMeasure.map (fun w : SnakePaths => -minimumLabelValue w.2) := by
  let μ := normalizedFiniteSnakeLaw.toMeasure
  let F (p : SnakePaths × I) := p.1.2 (p.2 : ℝ) - minimumLabelValue p.1.2
  let G (w : SnakePaths) := -minimumLabelValue w.2
  have hF : Measurable F :=
    ((show Continuous (fun p : SnakePaths × I => p.1.2 (p.2 : ℝ)) by fun_prop).measurable).sub
      (measurable_minimumLabelValue.comp measurable_fst.snd)
  have hG : Measurable G := (measurable_minimumLabelValue.comp measurable_snd).neg
  have hTree :
      ∀ᵐ w ∂μ, ∀ s t : I, finiteTreeSame 1 w.1 s t → w.2 s = w.2 t :=
    finiteSnakeLifetimeLabelLaw_ae_treeLabels zero_le_one normalizedExcursionRadialBridgeLaw
      ae_holder_normalizedExcursionRadialBridgeLaw
  have hMin : originalMinimumRootDistance =ᵐ[μ.prod (volume : Measure I)] F := by
    have hMarginal := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure I))
    filter_upwards [hMarginal.ae hTree] with p hp
    exact originalFiniteSnake_chainDistance_firstMinimum p.1.1 p.1.2 hp p.2
  rw [Measure.map_congr hMin]
  ext U hU
  let test : ℝ → ℝ≥0∞ := U.indicator 1
  have hTest : Measurable test := measurable_one.indicator hU
  rw [← lintegral_indicator_one hU, ← lintegral_indicator_one hU, lintegral_map hTest hF,
    lintegral_map hTest hG,
    lintegral_prod_symm (fun p : SnakePaths × I => test (F p)) (hTest.comp hF).aemeasurable]
  trans ∫⁻ _ : I, ∫⁻ w, test (G w) ∂μ
  · apply lintegral_congr
    intro r
    have hEq : (fun w => F (w, r)) =ᵐ[μ] G ∘ recodeUnitFiniteSnake r := by
      filter_upwards [normalizedFiniteSnakeLaw_ae_root_labels] with w hw
      change w.2 (r : ℝ) - minimumLabelValue w.2 =
        -minimumLabelValue (recodeUnitContourLabels r w.2)
      rw [minimumLabelValue_recode r w.2 (hw.2.trans hw.1.symm)]
      ring
    calc
      _ = ∫⁻ w, test (G (recodeUnitFiniteSnake r w)) ∂μ :=
        lintegral_congr_ae (hEq.mono fun w h => congrArg test h)
      _ = ∫⁻ w, test (G w) ∂(μ.map (recodeUnitFiniteSnake r)) :=
        (lintegral_map (hTest.comp hG) (measurable_recodeUnitFiniteSnake r)).symm
      _ = _ := by rw [normalizedFiniteSnakeLaw_recode_law r]
  · rw [lintegral_const, measure_univ, mul_one]

end WP.V5.Brownian.MeasuredReroot
