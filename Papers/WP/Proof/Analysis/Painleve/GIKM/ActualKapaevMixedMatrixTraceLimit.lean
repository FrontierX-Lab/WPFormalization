import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedSaddleTraceLimit

/-! A common sequence for the original matrix traces. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveCauchyActual PainleveKapaevActual
open scoped Topology

private theorem exists_seq_tendsto_finite_trace_of_L2 {X J : Type*} [MeasurableSpace X] [Finite J]
    {μ : Measure X} {L : Filter ℝ} [L.NeBot] [L.IsCountablyGenerated]
    {F : J → ℝ → Lp ℂ 2 μ} {B : J → Lp ℂ 2 μ} {V : J → ℝ → X → ℂ}
    (hF : ∀ j, Tendsto (F j) L (𝓝 (B j)))
    (hV : ∀ j, ∀ᶠ y in L, (F j y : X → ℂ) =ᵐ[μ] V j y) :
    ∃ y : ℕ → ℝ, Tendsto y atTop L ∧
      ∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => V j (y n) x) atTop (𝓝 (B j x)) := by
  classical
  let := Fintype.ofFinite J
  have hM (j : J) : TendstoInMeasure μ (V j) L (B j) :=
    TendstoInMeasure.congr' (hV j) EventuallyEq.rfl (tendstoInMeasure_of_tendsto_Lp (hF j))
  have hSeq (s : Finset J) : ∃ y : ℕ → ℝ, Tendsto y atTop L ∧
      ∀ᵐ x ∂μ, ∀ j ∈ s, Tendsto (fun n => V j (y n) x) atTop (𝓝 (B j x)) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨y, hy⟩ := exists_seq_tendsto L
      exact ⟨y, hy, .of_forall fun _ j hj => (Finset.notMem_empty j hj).elim⟩
    | insert j s hj ih =>
      obtain ⟨y, hy, hY⟩ := ih
      obtain ⟨k, hk, hK⟩ := ((hM j).comp hy).exists_seq_tendsto_ae
      refine ⟨y ∘ k, hy.comp hk.tendsto_atTop, ?_⟩
      filter_upwards [hY, hK] with x hx hxj
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact hxj
      · exact (hx l hl').comp hk.tendsto_atTop
  obtain ⟨y, hy, hY⟩ := hSeq Finset.univ
  exact ⟨y, hy, hY.mono fun _ hx j => hx j (Finset.mem_univ _)⟩

/-- One sequence of the original saddle normals realizes the mixed
boundary matrix of the entire analytic correction almost everywhere. -/
theorem exists_seq_kapaevMixedCorrectionMatrix_saddle_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevMixedMatrixDensity) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ x ∂(volume : Measure ℝ),
        Tendsto (fun n => kapaevMixedCorrectionMatrix a ρ f
          (saddleNormalPoint a x (if upper then y n else -y n))) atTop
          (𝓝 (fun i j : Fin 2 =>
            (1 : Mat2) i j + (kapaevMixedMatrixBoundary h upper f i j).2 x)) := by
  let p (j : Fin 2 × Fin 2) := (kapaevMixedPhysicalDensity h (f j.1 j.2)).2
  let F (j : Fin 2 × Fin 2) (y : ℝ) :=
    if upper then upperSaddleCauchyAtHeight h.positiveScale (p j) y
    else lowerSaddleCauchyAtDepth h.positiveScale (p j) y
  let B (j : Fin 2 × Fin 2) :=
    if upper then upperSaddleCauchyBoundary h.positiveScale (p j)
    else lowerSaddleCauchyBoundary h.positiveScale (p j)
  have hF (j : Fin 2 × Fin 2) : Tendsto (F j) (𝓝[>] (0 : ℝ)) (𝓝 (B j)) := by
    cases upper
    · exact (kapaevMixedSaddleCauchy_lower_trace h (f j.1 j.2)).1
    · exact (kapaevMixedSaddleCauchy_upper_trace h (f j.1 j.2)).1
  have hSmall : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ≤ 1 / 2000000 :=
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2000000))
  have hV (j : Fin 2 × Fin 2) : ∀ᶠ y in 𝓝[>] (0 : ℝ), (F j y : ℝ → ℂ) =ᵐ[volume]
      fun x => kapaevMixedSaddleCauchy a (f j.1 j.2)
        (saddleNormalPoint a x (if upper then y else -y)) := by
    filter_upwards [self_mem_nhdsWithin, hSmall] with y hy hy'
    have hy₀ : 0 < y := hy
    cases upper
    · exact (kapaevMixedSaddleCauchy_lower_trace h (f j.1 j.2)).2 hy₀ hy'
    · exact (kapaevMixedSaddleCauchy_upper_trace h (f j.1 j.2)).2 hy₀ hy'
  obtain ⟨y, hy, hp⟩ := exists_seq_tendsto_finite_trace_of_L2 hF hV
  have hb : ∀ᵐ x ∂(volume : Measure ℝ), ∀ j : Fin 2 × Fin 2,
      (kapaevMixedMatrixBoundary h upper f j.1 j.2).2 x = B j x +
        kapaevMixedCircleCauchy a ρ (f j.1 j.2) (saddleContour a x) +
        kapaevMixedExteriorCauchy a 1 ρ (f j.1 j.2).1.2.1 (saddleContour a x) +
        kapaevMixedExteriorCauchy a (-1) ρ (f j.1 j.2).1.2.2 (saddleContour a x) :=
    ae_all_iff.mpr fun j => kapaevMixedCauchyBoundary_saddle_ae h upper (f j.1 j.2)
  refine ⟨y, hy, ?_⟩
  filter_upwards [hp, hb] with x hPoint hRow
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let u := f i j
  let Z (n : ℕ) := saddleNormalPoint a x (if upper then y n else -y n)
  have hNormal : Tendsto Z atTop (𝓝 (saddleContour a x)) := by
    have hCont : Continuous (fun y : ℝ => saddleNormalPoint a x (if upper then y else -y)) := by
      cases upper
      · simp only [Bool.false_eq_true, ite_false, saddleNormalPoint]
        fun_prop
      · simp only [ite_true, saddleNormalPoint]
        fun_prop
    have h0 := (hCont.continuousAt (x := 0)).tendsto.comp (hy.mono_right nhdsWithin_le_nhds)
    simpa only [Z, saddleNormalPoint, neg_zero, ite_self, ofReal_zero, zero_mul, add_zero,
      Function.comp_def] using h0
  obtain ⟨hC, hP, hN⟩ := analyticAt_mixedSaddleCrossTerms h u x
  have hCP := (hC.continuousAt.tendsto.comp hNormal).add (hP.continuousAt.tendsto.comp hNormal)
  have hLimit := (hCP.add (hN.continuousAt.tendsto.comp hNormal)).add (hPoint (i, j))
  have hVal : (kapaevMixedMatrixBoundary h upper f i j).2 x =
      kapaevMixedCircleCauchy a ρ u (saddleContour a x) +
        kapaevMixedExteriorCauchy a 1 ρ u.1.2.1 (saddleContour a x) +
        kapaevMixedExteriorCauchy a (-1) ρ u.1.2.2 (saddleContour a x) + B (i, j) x := by
    rw [hRow (i, j)]
    dsimp only [u]
    ring
  rw [hVal]
  exact ((hLimit.congr fun _ =>
    (kapaevMixedPhysicalCauchy_eq_traced_sum a ρ u _).symm).const_add ((1 : Mat2) i j))

end WP.Analysis.PainleveKapaevSaddleActual
