import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedPositiveDensityEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedExteriorDensityEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCircleDensityEquation

/-! The actual divided Lax frame gives the original five-component fixed point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory PainleveKapaevActual
open scoped NNReal

/-- The exact original additive L² density solves all five components of the jump equation. -/
theorem actualDividedFiveComponent_densityEquation {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) {b : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound
      (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2)) i j) b) :
    let f := actualDividedFiveComponentMatrixDensity h hx hZero
    let u := kapaevFiveComponentMatrixBoundary h false f
    let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2))
    f = w + mulKapaevFiveComponentJump u w hw := by
  dsimp only
  funext i j
  exact Prod.ext (Prod.ext (Prod.ext
    (actualDividedFiveComponent_circle_densityEquation h hx hZero hw i j) (Prod.ext
      (actualDividedFiveComponent_exterior_densityEquation h hx hZero hw true i j)
      (actualDividedFiveComponent_exterior_densityEquation h hx hZero hw false i j)))
    (actualDividedFiveComponent_saddle_densityEquation h hx hZero hw i j))
    (actualDividedFiveComponent_positive_densityEquation h hx hZero hw i j)

private theorem small_norm_bound {M b W U : ℝ} (hlt : M * (2 * b) < 1)
    (hU : U ≤ M * (W + (2 * b) * U)) : U ≤ M * W / (1 - M * (2 * b)) := by
  apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
  rw [mul_add, ← mul_assoc] at hU
  rw [mul_sub, mul_one, mul_comm U]
  exact (sub_le_iff_le_add).mpr hU

/-- The actual Cauchy correction is the unique original small-norm solution. -/
theorem actualDividedFiveComponent_is_small_norm_solution {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) {b : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound
      (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2)) i j) b)
    (hSmall : kapaevFiveComponentBound ρ * (2 * (b : ℝ)) < 1) :
    let f := actualDividedFiveComponentMatrixDensity h hx hZero
    let u := kapaevFiveComponentMatrixBoundary h false f
    let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2))
    u = kapaevFiveComponentMatrixBoundary h false (w + mulKapaevFiveComponentJump u w hw) ∧
    ‖u‖ ≤ kapaevFiveComponentBound ρ * ‖w‖ / (1 - kapaevFiveComponentBound ρ * (2 * (b : ℝ))) := by
  let f := actualDividedFiveComponentMatrixDensity h hx hZero
  let u := kapaevFiveComponentMatrixBoundary h false f
  let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2))
  have hf : f = w + mulKapaevFiveComponentJump u w hw :=
    actualDividedFiveComponent_densityEquation h hx hZero hw
  refine ⟨congrArg (kapaevFiveComponentMatrixBoundary h false) hf, ?_⟩
  let M := kapaevFiveComponentBound ρ
  let g := mulKapaevFiveComponentJump u w hw
  have hM : 0 ≤ M := kapaevFiveComponentBound_nonneg h.positiveRadius
  change ‖u‖ ≤ M * ‖w‖ / (1 - M * (2 * (b : ℝ)))
  have hu : ‖u‖ ≤ M * ‖f‖ := norm_kapaevFiveComponentMatrixBoundary_lower_le h f
  have hg : ‖g‖ ≤ 2 * (b : ℝ) * ‖u‖ := norm_mulKapaevFiveComponentJump_le u w hw
  have hSum : ‖w + g‖ ≤ ‖w‖ + (2 * (b : ℝ)) * ‖u‖ :=
    (norm_add_le w g).trans (add_le_add_right hg ‖w‖)
  have hF : ‖f‖ ≤ ‖w‖ + (2 * (b : ℝ)) * ‖u‖ := by rw [hf]; exact hSum
  exact small_norm_bound hSmall (hu.trans (mul_le_mul_of_nonneg_left hF hM))

end WP.Analysis.PainleveKapaevSaddleActual
