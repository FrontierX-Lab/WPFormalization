import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedMatrixTraceLimit

/-! The analytic correction has the literal multiplicative jump on the original saddle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory PainleveCauchyActual PainleveKapaevActual
open scoped Topology NNReal

private lemma mulKapaevMixedMatrixJump_saddle_ae (u w : KapaevMixedMatrixDensity) {q : ℝ≥0}
    (hw : ∀ i j, KapaevMixedJumpBound (w i j) q) (i j : Fin 2) :
    ((mulKapaevMixedMatrixJump u w hw i j).2 : ℝ → ℂ) =ᵐ[volume]
      fun x => ∑ k, (u i k).2 x * (w k j).2 x := by
  let A (k : Fin 2) := mulContourDensity (u i k).2 (w k j).2 (hw k j).saddle
  have hSum : (mulKapaevMixedMatrixJump u w hw i j).2 = A 0 + A 1 := by
    change ∑ k : Fin 2, A k = _
    rw [Fin.sum_univ_two]
  rw [hSum]
  filter_upwards [Lp.coeFn_add (A 0) (A 1),
    mulContourDensity_ae (u i 0).2 (w 0 j).2 (hw 0 j).saddle,
    mulContourDensity_ae (u i 1).2 (w 1 j).2 (hw 1 j).saddle] with x h1 h2 h3
  change (A 0) x = _ at h2
  change (A 1) x = _ at h3
  change (A 0 + A 1) x = _
  rw [h1, Pi.add_apply, h2, h3, Fin.sum_univ_two]

private lemma kapaevMixedSaddle_matrix_jump_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (u w : KapaevMixedMatrixDensity) {q : ℝ≥0} (hw : ∀ i j, KapaevMixedJumpBound (w i j) q)
    (hu : u = kapaevMixedMatrixBoundary h false (w + mulKapaevMixedMatrixJump u w hw)) :
    let f := w + mulKapaevMixedMatrixJump u w hw
    ∀ᵐ x ∂(volume : Measure ℝ),
      (show Mat2 from fun i j => (1 : Mat2) i j + (kapaevMixedMatrixBoundary h true f i j).2 x) =
        ((1 : Mat2) + (show Mat2 from fun i j => (u i j).2 x)) *
          ((1 : Mat2) + (show Mat2 from fun i j =>
            (kapaevMixedPhysicalDensity h (w i j)).2 x)) := by
  intro f
  let v := kapaevMixedMatrixPhysicalDensity h f
  have hJump : kapaevMixedMatrixBoundary h true f = u + v :=
    kapaevMixedMatrixCorrection_jump h u w hw hu
  have hU : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i j,
      (kapaevMixedMatrixBoundary h true f i j).2 x = (u i j).2 x + (v i j).2 x := by
    rw [hJump]
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      Lp.coeFn_add (u i j).2 (v i j).2
  have hRestored : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i j,
      (v i j).2 x = (f i j).2 x * kapaevSaddleHalfPhase a x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => kapaevMixedPhysicalDensity_saddle_ae h (f i j)
  have hW : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i j,
      (kapaevMixedPhysicalDensity h (w i j)).2 x = (w i j).2 x * kapaevSaddleHalfPhase a x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => kapaevMixedPhysicalDensity_saddle_ae h (w i j)
  have hF : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i j,
      (f i j).2 x = (w i j).2 x + (mulKapaevMixedMatrixJump u w hw i j).2 x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      Lp.coeFn_add (w i j).2 (mulKapaevMixedMatrixJump u w hw i j).2
  have hM : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i j, (mulKapaevMixedMatrixJump u w hw i j).2 x =
      ∑ k, (u i k).2 x * (w k j).2 x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => mulKapaevMixedMatrixJump_saddle_ae u w hw i j
  filter_upwards [hU, hRestored, hW, hF, hM] with x h1 h2 h3 h4 h5
  let U : Mat2 := fun i j => (u i j).2 x
  let W : Mat2 := fun i j => (kapaevMixedPhysicalDensity h (w i j)).2 x
  have hEq : (fun i j => (v i j).2 x) = W + U * W := by
    ext i j
    change (v i j).2 x = W i j + (U * W) i j
    rw [h2 i j, h4 i j, h5 i j, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [U, W, h3]
    ring
  ext i j
  change (1 : Mat2) i j + (kapaevMixedMatrixBoundary h true f i j).2 x =
    ((1 + U) * (1 + W)) i j
  rw [h1 i j, show (v i j).2 x = (W + U * W) i j from congrFun (congrFun hEq i) j]
  have hMul : (1 + U) * (1 + W) = 1 + (U + (W + U * W)) := by noncomm_ring
  rw [hMul]
  rfl

/-- The analytic matrix approaches both original saddle traces along
physical normal sequences, and their relation is the physical right jump. -/
theorem exists_seq_kapaevMixedCorrectionMatrix_saddle_jump {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (u w : KapaevMixedMatrixDensity) {q : ℝ≥0}
    (hw : ∀ i j, KapaevMixedJumpBound (w i j) q)
    (hu : u = kapaevMixedMatrixBoundary h false (w + mulKapaevMixedMatrixJump u w hw)) :
    let f := w + mulKapaevMixedMatrixJump u w hw
    ∃ yp yn : ℕ → ℝ, Tendsto yp atTop (𝓝[>] (0 : ℝ)) ∧ Tendsto yn atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ x ∂(volume : Measure ℝ),
        let L : Mat2 := 1 + (show Mat2 from fun i j => (u i j).2 x)
        let J : Mat2 := 1 + (show Mat2 from fun i j => (kapaevMixedPhysicalDensity h (w i j)).2 x)
        Tendsto (fun n => kapaevMixedCorrectionMatrix a ρ f (saddleNormalPoint a x (-(yn n))))
          atTop (𝓝 L) ∧
        Tendsto (fun n => kapaevMixedCorrectionMatrix a ρ f (saddleNormalPoint a x (yp n)))
          atTop (𝓝 (L * J)) := by
  intro f
  obtain ⟨yp, hyp, hP⟩ := exists_seq_kapaevMixedCorrectionMatrix_saddle_trace h true f
  obtain ⟨yn, hyn, hN⟩ := exists_seq_kapaevMixedCorrectionMatrix_saddle_trace h false f
  refine ⟨yp, yn, hyp, hyn, ?_⟩
  filter_upwards [hN, hP, kapaevMixedSaddle_matrix_jump_ae h u w hw hu] with x hn hp hj
  change u = kapaevMixedMatrixBoundary h false f at hu
  change Tendsto (fun n => kapaevMixedCorrectionMatrix a ρ f (saddleNormalPoint a x (-(yn n))))
      atTop (𝓝 (fun i j : Fin 2 =>
        (1 : Mat2) i j + (kapaevMixedMatrixBoundary h false f i j).2 x)) at hn
  rw [← hu] at hn
  rw [hj] at hp
  exact ⟨hn, hp⟩

/-- The analytic correction for the literal original residuals has
exactly the original nilpotent saddle jump for sufficiently large scale. -/
theorem eventually_kapaevActualMixedCorrection_saddle_jump {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (σ : ℂ) (DPos DNeg : Mat2) :
    ∀ᶠ a : ℝ in atTop, ∃ h : KapaevMixedContourScale a ρ, ∃ q : ℝ≥0,
      ∃ hw : ∀ i j, KapaevMixedJumpBound (kapaevActualMixedResidualDensity h σ DPos DNeg i j) q,
        let w := kapaevActualMixedResidualDensity h σ DPos DNeg
        ∃ u : KapaevMixedMatrixDensity,
          u = kapaevMixedMatrixBoundary h false (w + mulKapaevMixedMatrixJump u w hw) ∧
          let f := w + mulKapaevMixedMatrixJump u w hw
          ∃ yp yn : ℕ → ℝ, Tendsto yp atTop (𝓝[>] (0 : ℝ)) ∧
            Tendsto yn atTop (𝓝[>] (0 : ℝ)) ∧ ∀ᵐ x ∂(volume : Measure ℝ),
              let L : Mat2 := 1 + (show Mat2 from fun i j => (u i j).2 x)
              let J : Mat2 := 1 + (σ / 2 * saddleJumpExponential a x) • saddleModelMatrix a
              Tendsto (fun n => kapaevMixedCorrectionMatrix a ρ f (saddleNormalPoint a x (-(yn n))))
                atTop (𝓝 L) ∧
              Tendsto (fun n => kapaevMixedCorrectionMatrix a ρ f (saddleNormalPoint a x (yp n)))
                atTop (𝓝 (L * J)) := by
  filter_upwards [eventually_actualMixedResidualDensity_small hρ hρ₁ σ DPos DNeg] with a ha
  obtain ⟨h, q, hSmall, hw⟩ := ha
  let w := kapaevActualMixedResidualDensity h σ DPos DNeg
  obtain ⟨u, hu, _⟩ := existsUnique_kapaevMixedMatrixCorrection h w hw hSmall
  obtain ⟨yp, yn, hyp, hyn, hTraces⟩ :=
    exists_seq_kapaevMixedCorrectionMatrix_saddle_jump h u w hw hu.1
  have hj : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i j,
      (kapaevMixedPhysicalDensity h (w i j)).2 x =
        (σ / 2 * saddleModelMatrix a i j) * saddleJumpExponential a x := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact (kapaevMixedPhysicalDensity_saddle_ae h (w i j)).trans
      ((kapaevSaddleResidualDensity_restore_ae h.positiveScale σ i j).trans
        (saddleModelJumpDensity_ae h.positiveScale σ i j))
  refine ⟨h, q, hw, u, hu.1, yp, yn, hyp, hyn, ?_⟩
  filter_upwards [hTraces, hj] with x hx hJ
  have hEq : (show Mat2 from fun i j => (kapaevMixedPhysicalDensity h (w i j)).2 x) =
      (σ / 2 * saddleJumpExponential a x) • saddleModelMatrix a := by
    ext i j
    rw [hJ i j, Matrix.smul_apply, smul_eq_mul]
    ring
  exact ⟨hx.1, by simpa only [hEq] using hx.2⟩

end WP.Analysis.PainleveKapaevSaddleActual
