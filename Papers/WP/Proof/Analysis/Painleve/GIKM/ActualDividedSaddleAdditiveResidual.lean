import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevDividedSaddleJump
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleCauchyTail

/-! The additive density of the physical saddle is exactly the original nonlinear residual. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Set PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

private lemma saddleNormalApproach_tendsto_saddleSides {a : ℝ} (ha : 0 < a) (q : ℝ) :
    Tendsto (saddleNormalPoint a q) (𝓝[>] (0 : ℝ))
      (𝓝[saddlePlusSide a] (saddleContour a q)) ∧
      Tendsto (saddleNormalPoint a q) (𝓝[<] (0 : ℝ))
        (𝓝[saddleMinusSide a] (saddleContour a q)) := by
  have hc : Continuous (saddleNormalPoint a q) := by unfold saddleNormalPoint; fun_prop
  have hz : saddleNormalPoint a q 0 = saddleContour a q := by simp [saddleNormalPoint]
  have h := (hc.continuousAt (x := 0)).tendsto
  rw [hz] at h
  obtain ⟨hP, hM⟩ := eventually_saddleNormalPoint_sides ha q
  exact ⟨tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, hP⟩,
    tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, hM⟩⟩

/-- The original additive jump entering the full saddle integral is the left trace times
the exact physical residual density. -/
theorem actualDividedSaddleAdditiveJump_eq_branch_mul_residual {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) :
    ∀ᵐ q : ℝ ∂volume,
      let z := saddleContour a q
      let W := Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x) i j)).1.2 q))
      ∀ i j, actualDividedSaddleAdditiveJump a x i j q =
        (actualDividedSaddleBranch a x (if q < 0 then -1 else 2) z * W) i j := by
  filter_upwards [actualKapaevDeformedCorrection_saddle_jump h hx hZero, volume.ae_ne (0 : ℝ)]
    with q hJ hq
  obtain ⟨R, L, hRP, hLM, hEq⟩ := hJ
  obtain ⟨hp, hm⟩ := saddleNormalApproach_tendsto_saddleSides h.positiveScale q
  obtain ⟨hB1, hB2⟩ := actualDividedSaddleBranch_tendsto_sides h hx hq
  have hR := tendsto_nhds_unique (hRP.comp hp) (hB1.comp hp)
  have hL := tendsto_nhds_unique (hLM.comp hm) (hB2.comp hm)
  dsimp only
  intro i j
  have ha := congrArg (fun N : Mat2 => N i j) hEq
  rw [hR, hL, mul_add, mul_one, Matrix.add_apply] at ha
  unfold actualDividedSaddleAdditiveJump
  exact (sub_eq_iff_eq_add).2 (by simpa only [add_comm] using ha)

end WP.Analysis.PainleveKapaevSaddleActual
