import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeGapResidual

/-! Minima of two separated compact subintervals of the actual bridge are almost surely distinct. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W : Measure WienerPath := standardWienerPathLaw.toMeasure
private abbrev A := actualBCMarkedProjectionVariance (1, 0)

private theorem minimum_exists {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (f : C(T, ℝ)) : ∃ t : T, ∀ u : T, f t ≤ f u := by
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set T).Nonempty) f.continuous.continuousOn
  exact ⟨t, fun u => ht (mem_univ u)⟩

/-- The least value on a nonempty compact time domain. -/
def actualArityBridgeMinimum {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (f : C(T, ℝ)) : ℝ := f (minimum_exists f).choose

theorem actualArityBridgeMinimum_le {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (f : C(T, ℝ)) (t : T) : actualArityBridgeMinimum f ≤ f t :=
  (minimum_exists f).choose_spec t

private theorem min_add_const {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (f : C(T, ℝ)) (a : ℝ) :
    actualArityBridgeMinimum (f + ContinuousMap.const T a) = actualArityBridgeMinimum f + a := by
  apply le_antisymm
  · exact actualArityBridgeMinimum_le _ (minimum_exists f).choose
  · unfold actualArityBridgeMinimum at *
    exact add_le_add ((minimum_exists f).choose_spec _) le_rfl

theorem continuous_actualArityBridgeMinimum {T : Type*}
    [TopologicalSpace T] [CompactSpace T] [Nonempty T] :
    Continuous (actualArityBridgeMinimum : C(T, ℝ) → ℝ) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  constructor
  · have h₁ := actualArityBridgeMinimum_le f (minimum_exists g).choose
    have h₂ := ContinuousMap.dist_apply_le_dist (f := f) (g := g) (minimum_exists g).choose
    rw [Real.dist_eq, abs_sub_le_iff] at h₂
    exact (sub_le_sub_right h₁ _).trans h₂.1
  · have h₁ := actualArityBridgeMinimum_le g (minimum_exists f).choose
    have h₂ := ContinuousMap.dist_apply_le_dist (f := f) (g := g) (minimum_exists f).choose
    rw [Real.dist_eq, abs_sub_le_iff] at h₂
    exact (sub_le_sub_right h₁ _).trans h₂.2

private theorem indep_paths_of_indep_evaluations
    {L R Ω : Type*} [TopologicalSpace L] [TopologicalSpace R]
    [CompactSpace L] [CompactSpace R] [SecondCountableTopology L] [SecondCountableTopology R]
    [T2Space L] [T2Space R] [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → C(L, ℝ)) (g : Ω → C(R, ℝ)) (s : Ω → ℝ)
    (h : IndepFun (fun ω => Sum.elim (f ω) (g ω)) s μ) :
    IndepFun (fun ω => (f ω, g ω)) s μ := by
  have he :
      (inferInstance : MeasurableSpace (L ⊕ R → ℝ)).comap
        (fun ω => Sum.elim (f ω) (g ω)) =
      (inferInstance : MeasurableSpace (C(L, ℝ) × C(R, ℝ))).comap
        (fun ω => (f ω, g ω)) := by
    change (MeasurableSpace.pi : MeasurableSpace (L ⊕ R → ℝ)).comap _ =
      (MeasurableSpace.prod _ _).comap (fun ω => (f ω, g ω))
    rw [MeasurableSpace.comap_prodMk]
    simp only [MeasurableSpace.pi, ContinuousMap.measurableSpace_eq_iSup_comap_eval,
      MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, iSup_sum]
    rfl
  unfold IndepFun Kernel.IndepFun at h ⊢
  rw [← he]
  exact h

private def leftRestriction (b : ArityTime) (B : WienerPath) : C(Iic b, ℝ) :=
  ⟨fun t => actualMarkedBridgeCenteredWiener B t,
    (actualMarkedBridgeCenteredWiener B).continuous.comp continuous_subtype_val⟩

private def rightRestriction (c d : ArityTime) (B : WienerPath) : C(Icc c d, ℝ) :=
  ⟨fun t => actualMarkedBridgeCenteredWiener B t,
    (actualMarkedBridgeCenteredWiener B).continuous.comp continuous_subtype_val⟩

/-- A compact interval entirely before the gap and one entirely after the gap have different
least Wiener bridge heights almost surely. -/
theorem actualArityBridge_separated_interval_minima_ne {b c d : ArityTime}
    (hbc : b < c) (hcd : c ≤ d) (hd : (d : ℝ) < 1) :
    letI : CompactSpace (Iic b) := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
    letI : Nonempty (Iic b) := ⟨⟨⟨0, le_rfl, zero_le_one⟩, b.2.1⟩⟩
    letI : Nonempty (Icc c d) := ⟨⟨c, le_rfl, hcd⟩⟩
    ∀ᵐ B ∂W, actualArityBridgeMinimum (leftRestriction b B) ≠
      actualArityBridgeMinimum (rightRestriction c d B) := by
  let : CompactSpace (Iic b) := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
  let : Nonempty (Iic b) := ⟨⟨⟨0, le_rfl, zero_le_one⟩, b.2.1⟩⟩
  let : Nonempty (Icc c d) := ⟨⟨c, le_rfl, hcd⟩⟩
  let S := actualArityBridgeGapCoordinate b c d
  let V := Var[S; W]
  have hA : 0 < A := actualBCMarkedProjectionVariance_pos _ (Or.inl one_ne_zero)
  have hV : 0 < V := by
    change 0 < Var[actualArityBridgeGapCoordinate b c d; W]
    rw [actualArityBridgeGapCoordinate_variance hbc hcd hd]
    exact add_pos (div_pos hA (sub_pos.mpr hbc)) (div_pos hA (sub_pos.mpr hd))
  let k := A / V
  have hk : k ≠ 0 := (div_pos hA hV).ne'
  let f := leftRestriction b
  let g (B : WienerPath) := rightRestriction c d B - ContinuousMap.const (Icc c d) (k * S B)
  let τ : Iic b ⊕ Icc c d → ArityTime := Sum.elim Subtype.val Subtype.val
  let K : Iic b ⊕ Icc c d → ℝ := Sum.elim (fun _ => 0) (fun _ => k)
  have hK (i : Iic b ⊕ Icc c d) :
      cov[fun B => actualMarkedBridgeCenteredWiener B (τ i), S; W] = K i * V := by
    cases i with
    | inl i =>
      change cov[fun B => actualMarkedBridgeCenteredWiener B i, S; W] = 0 * V
      rw [zero_mul]
      exact actualArityBridgeGapCoordinate_cov_left hbc hcd hd i.2
    | inr i =>
      change cov[fun B => actualMarkedBridgeCenteredWiener B i, S; W] = k * V
      rw [show k * V = A from div_mul_cancel₀ A hV.ne']
      exact actualArityBridgeGapCoordinate_cov_right hbc hd i.2.1 i.2.2
  have hI := actualArityBridgeGapResidual_indep τ K hK
  have he : (fun B => Sum.elim (f B) (g B)) =
      (fun B i => actualMarkedBridgeCenteredWiener B (τ i) - K i * S B) := by
    funext B i
    cases i with
    | inl i => change _ = _ - 0 * S B; simp [f, leftRestriction, τ]
    | inr i => rfl
  have hP := indep_paths_of_indep_evaluations f g S (he.symm ▸ hI)
  let M (p : C(Iic b, ℝ) × C(Icc c d, ℝ)) :=
    actualArityBridgeMinimum p.1 - actualArityBridgeMinimum p.2
  let D (B : WienerPath) := M (f B, g B)
  have hM : Measurable M :=
    (continuous_actualArityBridgeMinimum.comp continuous_fst).sub
      (continuous_actualArityBridgeMinimum.comp continuous_snd) |>.measurable
  have hL := actualArityBridgeGapCoordinate_hasGaussianLaw b c d
  have hS : AEMeasurable S W := hL.aemeasurable
  have hX (t : ArityTime) :
      Measurable (fun B : WienerPath => actualMarkedBridgeCenteredWiener B t) := by
    have h := (ContinuousMap.measurable_eval t).comp (measurable_actualMarkedBridgeWiener 0)
    change Measurable (fun B : WienerPath => actualMarkedBridgeCenteredWiener B t + (t : ℝ) * 0)
      at h
    simpa only [mul_zero, add_zero] using h
  have hD : AEMeasurable D W := by
    have hf : Measurable f := ContinuousMap.measurable_iff_eval.mpr fun t => hX t
    have hg : AEMeasurable g W := by
      have hg' : Measurable (rightRestriction c d) :=
        ContinuousMap.measurable_iff_eval.mpr fun t => hX t
      have hconst := ContinuousMap.continuous_const' (X := Icc c d) (Y := ℝ)
      exact hg'.aemeasurable.sub (hconst.measurable.comp_aemeasurable (aemeasurable_const.mul hS))
    exact hM.comp_aemeasurable (hf.aemeasurable.prodMk hg)
  have hProd : W.map (fun B => (D B, S B)) = (W.map D).prod (W.map S) :=
    (hP.comp hM measurable_id).map_prod_eq_prod_map_map hD hS
  have hSnull : NullSingletonClass (W.map S) := by
    rw [hL.map_eq_gaussianReal]
    exact nullSingletonClass_gaussianReal (Real.toNNReal_pos.2 hV).ne'
  let E : Set (ℝ × ℝ) := {p | p.2 = p.1 / k}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_snd (measurable_fst.div_const _)
  have hZero : W {B | S B = D B / k} = 0 := by
    change W ((fun B => (D B, S B)) ⁻¹' E) = 0
    rw [← Measure.map_apply_of_aemeasurable (hD.prodMk hS) hE, hProd, Measure.prod_apply hE]
    have hSection (x : ℝ) : Prod.mk x ⁻¹' E = {x / k} := by ext; rfl
    simp [hSection]
  have hDiff : ∀ᵐ B ∂W, S B ≠ D B / k := by
    exact ae_iff.2 (by simpa only [not_not] using hZero)
  filter_upwards [hDiff] with B hB hEq
  have hr : rightRestriction c d B = g B + ContinuousMap.const (Icc c d) (k * S B) := by
    ext t
    simp [g]
  rw [hr, min_add_const] at hEq
  apply hB
  apply (eq_div_iff hk).2
  change S B * k = actualArityBridgeMinimum (f B) - actualArityBridgeMinimum (g B)
  linarith

/-- A single bridge path cannot attain its overall least height on both separated intervals. -/
theorem actualArityBridge_separated_intervals_no_two_minima {b c d : ArityTime}
    (hbc : b < c) (hcd : c ≤ d) (hd : (d : ℝ) < 1) :
    ∀ᵐ B ∂W, ∀ s t : ArityTime, s ≤ b → c ≤ t → t ≤ d →
      (∀ u : ArityTime, actualMarkedBridgeCenteredWiener B s ≤
        actualMarkedBridgeCenteredWiener B u) →
      (∀ u : ArityTime, actualMarkedBridgeCenteredWiener B t ≤
        actualMarkedBridgeCenteredWiener B u) → False := by
  let : CompactSpace (Iic b) := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
  let : Nonempty (Iic b) := ⟨⟨⟨0, le_rfl, zero_le_one⟩, b.2.1⟩⟩
  let : Nonempty (Icc c d) := ⟨⟨c, le_rfl, hcd⟩⟩
  filter_upwards [actualArityBridge_separated_interval_minima_ne hbc hcd hd] with B h
  intro s t hs ht hd' hMinS hMinT
  have hS : actualArityBridgeMinimum (leftRestriction b B) = actualMarkedBridgeCenteredWiener B s :=
    le_antisymm (actualArityBridgeMinimum_le (leftRestriction b B) ⟨s, hs⟩) (hMinS _)
  have hT : actualArityBridgeMinimum (rightRestriction c d B) =
      actualMarkedBridgeCenteredWiener B t :=
    le_antisymm (actualArityBridgeMinimum_le (rightRestriction c d B) ⟨t, ht, hd'⟩) (hMinT _)
  exact h (hS.trans ((le_antisymm (hMinS t) (hMinT s)).trans hT.symm))

end WP.V5.Brownian.BC.OrdinaryOffspring
