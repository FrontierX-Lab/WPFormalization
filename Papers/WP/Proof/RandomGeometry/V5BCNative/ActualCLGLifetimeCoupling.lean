import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCLGAncestorCoupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeLatentCoupling

/-! From a high-probability coupling of the original lifetimes, construct
the actual matched finite and proper plane metric-ball coupling of CLG. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open WP.V5.Brownian.TangentCoding

private theorem strict_plane_map_compProd {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → PlaneSnakeTransientLifetime) (hX : Measurable X)
    (ν : ProbabilityMeasure PlaneSnakeTransientLifetime) (hν : P.map X = ν.toMeasure) :
    (P ⊗ₘ planeSnakeLabelKernel.comap (fun ω => (X ω).val) (measurable_subtype_coe.comp hX)).map
      (fun w => (X w.1, w.2)) = (planeSnakeLifetimeLabelLaw ν).toMeasure := by
  let K : Kernel PlaneSnakeTransientLifetime C(ℝ, ℝ) := planeSnakeLabelKernel.comap Subtype.val measurable_subtype_coe
  let _ : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ measurable_subtype_coe
  let η := planeSnakeLabelKernel.comap (fun ω => (X ω).val) (measurable_subtype_coe.comp hX)
  let _ : IsMarkovKernel η := Kernel.IsMarkovKernel.comap _ (measurable_subtype_coe.comp hX)
  have hRead : Measurable (fun w : Ω × C(ℝ, ℝ) => (X w.1, w.2)) :=
    (hX.comp measurable_fst).prodMk measurable_snd
  change (P ⊗ₘ η).map (fun w => (X w.1, w.2)) = ν.toMeasure ⊗ₘ K
  ext S hS
  rw [Measure.map_apply hRead hS, Measure.compProd_apply (hRead hS), Measure.compProd_apply hS, ← hν,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hX]
  rfl

theorem planeProper_map_injective (μ₁ μ₂ : Measure NonnegativeProperPlanePaths)
    (h : μ₁.map (fun w => w.val.val) = μ₂.map (fun w => w.val.val)) : μ₁ = μ₂ := by
  let drop (w : NonnegativeProperPlanePaths) : LifetimeLabelPaths := w.val.val
  have hd : Measurable drop := measurable_subtype_coe.comp measurable_subtype_coe
  ext S hS
  have hSpace : (inferInstance : MeasurableSpace NonnegativeProperPlanePaths) =
      MeasurableSpace.comap drop (inferInstance : MeasurableSpace LifetimeLabelPaths) := by
    change (inferInstance : MeasurableSpace ProperPlanePaths).comap Subtype.val = _
    exact MeasurableSpace.comap_comp
  have hS' : MeasurableSet[MeasurableSpace.comap drop inferInstance] S := hSpace ▸ hS
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS'
  rw [← Measure.map_apply hd hU, ← Measure.map_apply hd hU, h]

private theorem rescaled_inverse_lifetime {Λ : ℝ} (hΛ : 0 < Λ) (e : C(ℝ, ℝ)) :
    scaledRadialLifetime Λ (scaledRadialLifetime Λ⁻¹ e) = e := by
  ext t
  change Λ ^ 2 * ((Λ⁻¹) ^ 2 * e ((t / Λ ^ 4) / (Λ⁻¹) ^ 4)) = e t
  rw [div_div, inv_pow Λ 4, mul_inv_cancel₀ (pow_ne_zero _ hΛ.ne'), div_one, inv_pow Λ 2, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hΛ.ne'), one_mul]

private theorem rescaled_inverse_labels {Λ : ℝ} (hΛ : 0 < Λ) (z : C(ℝ, ℝ)) :
    scaledFiniteSnakeLabels Λ (scaledFiniteSnakeLabels Λ⁻¹ z) = z := by
  ext t
  change Λ * (Λ⁻¹ * z ((t / Λ ^ 4) / (Λ⁻¹) ^ 4)) = z t
  rw [div_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hΛ.ne'), div_one, ← mul_assoc,
    mul_inv_cancel₀ hΛ.ne', one_mul]

/-- The two original label kernels, their common low-ancestor event, and
the paired window geometry yield the existing measured tangent predicate.
The remaining probabilistic inputs are the original lifetime coupling and
its high outside-minimum event, with the canonical plane lifetime marginal. -/
theorem actual_CLGLocalizedPathPair_of_high_lifetime_event
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq Ω]
    (r Λ ε : ℝ≥0) (hr : 0 < r) (hΛ : 0 < (Λ : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ (Λ : ℝ) ^ 4)
    (haMid : a ≤ (Λ : ℝ) ^ 4 / 2) (hMidb : (Λ : ℝ) ^ 4 / 2 ≤ b)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(ℝ, ℝ)) (X : Ω → PlaneSnakeTransientLifetime)
    (heM : Measurable e) (hXM : Measurable X) (heLaw : P.map e = (scaledExcursionRadialBridgeLaw Λ).toMeasure)
    (ν : ProbabilityMeasure PlaneSnakeTransientLifetime) (hν : P.map X = ν.toMeasure)
    (μP : ProbabilityMeasure NonnegativeProperPlanePaths)
    (hPlaneLaw : μP.toMeasure.map (fun w => w.val.val) = (planeSnakeLifetimeLabelLaw ν).toMeasure.map
      (fun p => (p.1.val.val, p.2)))
    (A : ℝ≥0) (hA : 1 < A)
    (hLow : 1 - (ε : ℝ) / 2 ≤ (planeSnakeLifetimeLabelLaw ν).toMeasure.real
      (planeThreeLowAncestorEvent A (10 * (r : ℝ))))
    (F : Set Ω) (hF : MeasurableSet F) (hMass : 1 - (ε : ℝ) / 2 ≤ P.real F)
    (hLife : ∀ ω ∈ F,
      (∀ t ∈ finiteEndWindows ((Λ : ℝ) ^ 4) a b, e ω t = (X ω).val.val (tangentTime ((Λ : ℝ) ^ 4) a t)) ∧
      sInf (e ω '' Icc a b) = sInf ((X ω).val.val '' (Iic (b - (Λ : ℝ) ^ 4) ∪ Ici a)) ∧
      (A : ℝ) ^ 4 < sInf ((X ω).val.val '' (Iic (b - (Λ : ℝ) ^ 4) ∪ Ici a))) :
    CLGLocalizedPathPair normalizedFiniteSnakeLaw.toMeasure μP.toMeasure r Λ hΛ ε := by
  let T := (Λ : ℝ) ^ 4
  let ΩQ := (Ω × C(ℝ, ℝ)) × (Ω × C(ℝ, ℝ))
  obtain ⟨Q, hQ, hFin, hPlane, hMatch⟩ := couple_transient_snake_labels_over_lifetime_event hΛ ha hab hb
    P e X heM hXM heLaw F hF (fun ω hw => ⟨(hLife ω hw).1, (hLife ω hw).2.1⟩)
  let _ : IsProbabilityMeasure Q := hQ
  let M : Set ΩQ := {q | q.1.1 = q.2.1 ∧ q.1.1 ∈ F ∧
    ∀ t ∈ finiteEndWindows T a b, q.1.2 t = q.2.2 (tangentTime T a t)}
  have hM : MeasurableSet M := by
    let _ : CompactSpace (finiteEndWindows T a b) :=
      isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)
    let f := finiteLabelWindow T a b
    let g := planeLabelWindow (T := T) hab
    have hEq : M = {q | q.1.1 = q.2.1 ∧ q.1.1 ∈ F ∧ f q.1.2 = g q.2.2} := by
      ext q
      simp only [M, mem_ofPred_eq]
      apply and_congr_right'
      apply and_congr_right'
      exact ⟨fun h => ContinuousMap.ext (fun t => h t t.property),
        fun h t ht => congrArg (fun z : C(finiteEndWindows T a b, ℝ) => z ⟨t, ht⟩) h⟩
    rw [hEq]
    exact (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).inter
      ((measurable_fst.fst hF).inter (measurableSet_eq_fun
        ((measurable_finiteLabelWindow T a b).comp measurable_fst.snd)
        ((measurable_planeLabelWindow hab).comp measurable_snd.snd)))
  let p (q : ΩQ) := (X q.2.1, q.2.2)
  have hp : Measurable p := (hXM.comp measurable_snd.fst).prodMk measurable_snd.snd
  have hpLaw : Q.map p = (planeSnakeLifetimeLabelLaw ν).toMeasure := by
    let p₀ (q : Ω × C(ℝ, ℝ)) := (X q.1, q.2)
    have hp₀ : Measurable p₀ := (hXM.comp measurable_fst).prodMk measurable_snd
    change Q.map (p₀ ∘ Prod.snd) = _
    rw [← Measure.map_map hp₀ measurable_snd, hPlane]
    exact strict_plane_map_compProd P X hXM ν hν
  let L := p ⁻¹' planeThreeLowAncestorEvent A (10 * (r : ℝ))
  have hL : MeasurableSet L := hp (measurableSet_planeThreeLowAncestorEvent _ _)
  have hQL : 1 - (ε : ℝ) / 2 ≤ Q.real L := by
    change 1 - (ε : ℝ) / 2 ≤ (Q L).toReal
    rw [← Measure.map_apply hp (measurableSet_planeThreeLowAncestorEvent _ _), hpLaw]
    exact hLow
  have hQM : 1 - (ε : ℝ) / 2 ≤ Q.real M := by
    change 1 - (ε : ℝ) / 2 ≤ (Q M).toReal
    rw [show Q M = P F from hMatch]
    exact hMass
  have hFull : 1 - (ε : ℝ≥0∞) ≤ Q (M ∩ L) := by
    have hBound := measureReal_union_le (μ := Q) Mᶜ Lᶜ
    rw [← compl_inter, probReal_compl_eq_one_sub (hM.inter hL),
      probReal_compl_eq_one_sub hM, probReal_compl_eq_one_sub hL] at hBound
    have hR : 1 - (ε : ℝ) ≤ Q.real (M ∩ L) := by linarith only [hQL, hQM, hBound]
    by_cases hε : ε ≤ 1
    · apply (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
        (measure_ne_top _ _)).mp
      rw [ENNReal.toReal_sub_of_le (by exact_mod_cast hε) ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.coe_toReal]
      exact hR
    · rw [tsub_eq_zero_of_le (by exact_mod_cast (le_of_not_ge hε : 1 ≤ ε))]
      exact zero_le
  let u (q : ΩQ) : NonnegativePlanePaths := (⟨(p q).1.val.val, (p q).1.val.property.1⟩, (p q).2)
  have hu : Measurable u := ((measurable_subtype_coe.comp (measurable_subtype_coe.comp hp.fst)).subtype_mk).prodMk hp.snd
  have huProper : ∀ᵐ q ∂Q, properPlaneCode (u q) := by
    have h := planeSnakeLifetimeLabelLaw_ae_proper ν
    rw [← hpLaw] at h
    exact ae_of_ae_map hp.aemeasurable h
  obtain ⟨proper, hProper, hCoords⟩ := proper_plane_readout_of_ae Q u hu huProper
  have hRootTree : ∀ᵐ q ∂Q, (p q).2 0 = 0 ∧
      ∀ s t, planeTreeSame (p q).1.val.val s t → (p q).2 s = (p q).2 t := by
    have h := planeSnakeLifetimeLabelLaw_ae_root_and_treeLabels ν
    rw [← hpLaw] at h
    exact ae_of_ae_map hp.aemeasurable h
  let f (q : ΩQ) : LifetimeLabelPaths := (e q.1.1, q.1.2)
  have hf : Measurable f := (heM.comp measurable_fst.fst).prodMk measurable_fst.snd
  have hfLaw : Q.map f = (P ⊗ₘ (finiteSnakeLabelKernelOnPaths (pow_nonneg hΛ.le 4)).comap e heM).map
      (fun w => (e w.1, w.2)) := by
    let f₀ (q : Ω × C(ℝ, ℝ)) := (e q.1, q.2)
    have hf₀ : Measurable f₀ := (heM.comp measurable_fst).prodMk measurable_snd
    change Q.map (f₀ ∘ Prod.fst) = _
    rw [← Measure.map_map hf₀ measurable_fst, hFin]
  let unit (q : ΩQ) : LifetimeLabelPaths := (scaledRadialLifetime (Λ : ℝ)⁻¹ (f q).1,
    scaledFiniteSnakeLabels (Λ : ℝ)⁻¹ (f q).2)
  have hUnit : Measurable unit := ((measurable_scaledRadialLifetime _).comp hf.fst).prodMk
    ((measurable_scaledFiniteSnakeLabels _).comp hf.snd)
  have hUnitLaw : Q.map unit = normalizedFiniteSnakeLaw.toMeasure :=
    finiteSnake_unitMarginal_of_scaled_lifetime P hΛ e heM heLaw Q f hf hfLaw
  let read (q : ΩQ) : LifetimeLabelPaths × NonnegativeProperPlanePaths := (unit q, proper q)
  have hRead : Measurable read := hUnit.prodMk hProper
  let Q' := Q.map read
  let _ : IsProbabilityMeasure Q' := (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).mpr hQ
  have hQ'Fin : Q'.map Prod.fst = normalizedFiniteSnakeLaw.toMeasure := by
    rw [Measure.map_map measurable_fst hRead]
    exact hUnitLaw
  have hQ'Plane : Q'.map Prod.snd = μP.toMeasure := by
    rw [Measure.map_map measurable_snd hRead]
    apply planeProper_map_injective
    let drop (w : NonnegativeProperPlanePaths) : LifetimeLabelPaths := w.val.val
    let paths (t : PlaneSnakeTransientLifetime × C(ℝ, ℝ)) : LifetimeLabelPaths := (t.1.val.val, t.2)
    have hd : Measurable drop := measurable_subtype_coe.comp measurable_subtype_coe
    have hpaths : Measurable paths :=
      ((measurable_subtype_coe.comp measurable_subtype_coe).comp measurable_fst).prodMk measurable_snd
    change (Q.map proper).map drop = μP.toMeasure.map drop
    have hPL : μP.toMeasure.map drop = (planeSnakeLifetimeLabelLaw ν).toMeasure.map paths := hPlaneLaw
    rw [hPL, Measure.map_map hd hProper, ← hpLaw, Measure.map_map hpaths hp]
    exact Measure.map_congr hCoords
  let Good : Set ΩQ := {q | q ∈ M ∩ L ∧ (proper q).val.val = ((p q).1.val.val, (p q).2) ∧
    ((p q).2 0 = 0 ∧ ∀ s t, planeTreeSame (p q).1.val.val s t → (p q).2 s = (p q).2 t)}
  have hGood : Q Good = Q (M ∩ L) := by
    apply measure_congr
    filter_upwards [hCoords, hRootTree] with q hCoord hStatus
    exact propext ⟨fun h => h.1, fun h => ⟨h, hCoord, hStatus⟩⟩
  have hGoodMass : 1 - (ε : ℝ≥0∞) ≤ Q Good := by rwa [hGood]
  have hImage : 1 - (ε : ℝ≥0∞) ≤ Q' (read '' Good) :=
    hGoodMass.trans (Measure.le_map_apply_image hRead.aemeasurable Good)
  have hAR : (1 : ℝ) < A := by exact_mod_cast hA
  have hA₂ : (A : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith only [hAR, sq_nonneg ((A : ℝ) - 1)]
  have hA₄ : (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 4 := by nlinarith only [hA₂, hAR, sq_nonneg ((A : ℝ) ^ 2 - 1)]
  refine actual_CLGLocalizedPathPair_of_matched_ancestor_event Q' μP.toMeasure hQ'Fin hQ'Plane r Λ ε hr hΛ
    ha hab hb haMid hMidb A.property hA₂ hA₄ (read '' Good) hImage ?_
  dsimp only
  rintro _ ⟨q, ⟨⟨hE, hEll⟩, hCoordsQ, hZ, hTree⟩, rfl⟩
  obtain ⟨hSame, hFq, hLabel⟩ := hE
  obtain ⟨hLifeMatch, hMidMatch, hHigh⟩ := hLife q.1.1 hFq
  obtain ⟨hLow₁, hLow₂, hLow₃⟩ := planeThreeLowAncestorEvent_lows hEll
  have hAt (x y : ℝ) (h : ∃ s ∈ Icc x y, (p q).2 (planeAncestorRight (p q).1.val.val s) < -(10 * (r : ℝ))) :
      ∃ s ∈ Icc x y, (p q).2 (planeAncestorRight (p q).1.val.val s) ≤ -10 * (r : ℝ) := by
    obtain ⟨s, hs, hS⟩ := h
    exact ⟨s, hs, by simpa only [neg_mul] using hS.le⟩
  dsimp only [read, unit]
  rw [rescaled_inverse_lifetime hΛ, rescaled_inverse_labels hΛ, hCoordsQ]
  refine ⟨(X q.2.1).val.property.2.1, hZ, (X q.2.1).property.1, (X q.2.1).property.2, hTree,
    ?_, ?_, ?_, hLabel, hAt _ _ hLow₁, hAt _ _ hLow₂, hAt _ _ hLow₃⟩
  · dsimp [p, f]
    simpa only [hSame] using hLifeMatch
  · dsimp [p, f]
    simpa only [hSame] using hMidMatch
  · dsimp [p]
    simpa only [hSame] using hHigh

end WP.V5.Brownian.BC.WPQStarClassCoupling
