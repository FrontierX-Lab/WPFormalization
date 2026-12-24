import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevVariableSaddleDensity

/-! Normal traces for the mixed correction with the exact variable saddle jump. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory
open PainleveKapaevActual PainleveInfinityActual PainleveVerticalActual
open scoped NNReal Topology

/-- The inverse matching matrix cancels the jump between the inner and outer frames. -/
theorem kapaevInversePhysicalMatch_mul_local {a : ℝ} (ha : 0 < a) (σ : ℂ) {u : ℂ}
    (hu : u ∈ slitPlane) (hSize : ‖u‖ < 5 * a)
    (hSector : kapaevAiryCoordinate a u ∈ ActualAiry.normalizedAiryDomain) :
    let z := u - 2 * (a : ℂ)
    (kapaevAirySaddlePhysicalMatch a σ u).adjugate * kapaevAirySaddleLocalModel a σ u =
      kapaevSaddleOuterGauge a σ u * phaseDiagonal (kapaevG a z) := by
  intro z
  let M := kapaevAirySaddlePhysicalMatch a σ u
  let L := kapaevAirySaddleLocalModel a σ u
  let P := kapaevSaddleOuterGauge a σ u
  let G := kapaevG a z
  have hDet := det_kapaevAirySaddlePhysicalMatch ha σ hu hSize hSector
  have hAdj : M.adjugate * M = 1 := by
    rw [Matrix.adjugate_mul]
    change (kapaevAirySaddlePhysicalMatch a σ u).det • (1 : Mat2) = 1
    rw [hDet, one_smul]
  have hInv := kapaevSaddleOuterGaugeInv_mul ha σ hu
  have hMatch : M * (P * phaseDiagonal G) = L := by
    have hDiag : Matrix.diagonal ![exp (-G), exp G] = phaseDiagonal (-G) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [phaseDiagonal]
    change (L * Matrix.diagonal ![exp (-G), exp G] * kapaevSaddleOuterGaugeInv a σ u) *
      (P * phaseDiagonal G) = L
    rw [hDiag]
    calc
      _ = L * phaseDiagonal (-G) * (kapaevSaddleOuterGaugeInv a σ u * P) *
          phaseDiagonal G := by simp only [mul_assoc]
      _ = L * (phaseDiagonal (-G) * phaseDiagonal G) := by rw [hInv, mul_one, mul_assoc]
      _ = L := by rw [(phaseDiagonal_inverse G).2, mul_one]
  change M.adjugate * L = P * phaseDiagonal G
  rw [← hMatch, ← mul_assoc, hAdj, one_mul]

/-- The mixed small-norm solution has the exact variable saddle jump along physical normals. -/
theorem eventually_kapaevVariableMixedCorrection_saddle_jump {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (σ : ℂ) (DPos DNeg : Mat2) :
    ∀ᶠ a : ℝ in atTop, ∃ h : KapaevMixedContourScale a ρ, ∃ q : ℝ≥0,
      ∃ hw : ∀ i j, KapaevMixedJumpBound (kapaevVariableMixedResidualDensity h σ DPos DNeg i j) q,
        let w := kapaevVariableMixedResidualDensity h σ DPos DNeg
        ∃ u : KapaevMixedMatrixDensity,
          u = kapaevMixedMatrixBoundary h false (w + mulKapaevMixedMatrixJump u w hw) ∧
          let f := w + mulKapaevMixedMatrixJump u w hw
          ∃ yp yn : ℕ → ℝ, Tendsto yp atTop (𝓝[>] (0 : ℝ)) ∧
            Tendsto yn atTop (𝓝[>] (0 : ℝ)) ∧ ∀ᵐ x ∂(volume : Measure ℝ),
              let L : Mat2 := 1 + (show Mat2 from fun i j => (u i j).2 x)
              let J : Mat2 := 1 + (σ / 2 * saddleJumpExponential a x) •
                kapaevVariableSaddleMatrix a x
              Tendsto (fun n => kapaevMixedCorrectionMatrix a ρ f (saddleNormalPoint a x (-(yn n))))
                atTop (𝓝 L) ∧
              Tendsto (fun n => kapaevMixedCorrectionMatrix a ρ f (saddleNormalPoint a x (yp n)))
                atTop (𝓝 (L * J)) := by
  filter_upwards [eventually_kapaevVariableMixedResidualDensity_small hρ hρ₁ σ DPos DNeg]
    with a ha
  obtain ⟨h, q, hSmall, hw⟩ := ha
  let w := kapaevVariableMixedResidualDensity h σ DPos DNeg
  obtain ⟨u, hu, _⟩ := existsUnique_kapaevMixedMatrixCorrection h w hw hSmall
  obtain ⟨yp, yn, hyp, hyn, hTraces⟩ :=
    exists_seq_kapaevMixedCorrectionMatrix_saddle_jump h u w hw hu.1
  have hJump : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i j,
      (kapaevMixedPhysicalDensity h (w i j)).2 x =
        (σ / 2 * kapaevVariableSaddleMatrix a x i j) * saddleJumpExponential a x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      kapaevVariableMixedResidualDensity_saddle_restore_ae h σ DPos DNeg i j
  refine ⟨h, q, hw, u, hu.1, yp, yn, hyp, hyn, ?_⟩
  filter_upwards [hTraces, hJump] with x hx hJ
  have hEq : (show Mat2 from fun i j => (kapaevMixedPhysicalDensity h (w i j)).2 x) =
      (σ / 2 * saddleJumpExponential a x) • kapaevVariableSaddleMatrix a x := by
    ext i j
    rw [hJ i j, Matrix.smul_apply, smul_eq_mul]
    ring
  exact ⟨hx.1, by simpa only [hEq] using hx.2⟩

end WP.Analysis.PainleveKapaevSaddleActual
