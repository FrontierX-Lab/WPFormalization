import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedRemainderEightRays
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedEntireRemainderGrowth
import Papers.WP.Proof.Analysis.Painleve.GIKM.CubicEntireSectorBound

/-! Exact Cauchy reconstruction of the original divided Lax frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix Metric Set PainleveKapaevActual PainleveCauchyActual PainleveSpectralConeActual
open scoped Topology Matrix.Norms.Elementwise

private theorem spectralRay_add_period (r θ : ℝ) :
    spectralConeRay r (θ + 2 * Real.pi) = spectralConeRay r θ := by
  rw [spectralConeRay, spectralConeRay, ofReal_add, mul_add, exp_add,
    mul_comm I ((2 * Real.pi : ℝ) : ℂ)]
  push_cast
  rw [exp_two_pi_mul_I, mul_one]

private theorem norm_le_of_eight_ray_bounds {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hGrowth : ∀ z, ‖F z‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ 3))
    (hRays : ∀ k : Fin 8, ∀ r ≥ (0 : ℝ), ‖F (spectralConeRay r (actualDividedRemainderRayAngle k))‖ ≤ C) :
    ∀ z : ℂ, ‖F z‖ ≤ C := by
  let θ := actualDividedRemainderRayAngle
  have hAngles (k : Fin 7) : θ k.castSucc < θ k.succ ∧
      θ k.succ - θ k.castSucc < Real.pi / 3 := by
    fin_cases k <;> constructor <;> norm_num [θ, actualDividedRemainderRayAngle] <;>
      linarith [Real.pi_pos]
  have hBand (k : Fin 7) {φ r : ℝ} (hφ : φ ∈ Icc (θ k.castSucc) (θ k.succ)) (hr : 0 ≤ r) :
      ‖F (spectralConeRay r φ)‖ ≤ C :=
    norm_entire_le_on_spectralRay_of_cubic_growth hF hA hB hGrowth (hAngles k).1
      (hAngles k).2 (hRays k.castSucc) (hRays k.succ) hφ hr
  have hTop : θ 7 < θ 0 + 2 * Real.pi := by
    norm_num [θ, actualDividedRemainderRayAngle]
    linarith [Real.pi_pos]
  have hTopGap : θ 0 + 2 * Real.pi - θ 7 < Real.pi / 3 := by
    norm_num [θ, actualDividedRemainderRayAngle]
    linarith [Real.pi_pos]
  have hWrap {φ r : ℝ} (hφ : φ ∈ Icc (θ 7) (θ 0 + 2 * Real.pi)) (hr : 0 ≤ r) :
      ‖F (spectralConeRay r φ)‖ ≤ C :=
    norm_entire_le_on_spectralRay_of_cubic_growth hF hA hB hGrowth hTop hTopGap
      (hRays 7) (fun r hr => by rw [spectralRay_add_period]; exact hRays 0 r hr) hφ hr
  have hAll {φ r : ℝ} (hp : φ ∈ Icc (-Real.pi) Real.pi) (hr : 0 ≤ r) :
      ‖F (spectralConeRay r φ)‖ ≤ C := by
    rcases le_or_gt φ (θ 0) with h₀ | h₀
    · rw [← spectralRay_add_period r φ]
      apply hWrap _ hr
      refine ⟨?_, add_le_add_left h₀ _⟩
      change 9 * Real.pi / 10 ≤ φ + 2 * Real.pi
      linarith [hp.1, Real.pi_pos]
    rcases le_or_gt φ (θ 1) with h₁ | h₁
    · exact hBand 0 ⟨h₀.le, h₁⟩ hr
    rcases le_or_gt φ (θ 2) with h₂ | h₂
    · exact hBand 1 ⟨h₁.le, h₂⟩ hr
    rcases le_or_gt φ (θ 3) with h₃ | h₃
    · exact hBand 2 ⟨h₂.le, h₃⟩ hr
    rcases le_or_gt φ (θ 4) with h₄ | h₄
    · exact hBand 3 ⟨h₃.le, h₄⟩ hr
    rcases le_or_gt φ (θ 5) with h₅ | h₅
    · exact hBand 4 ⟨h₄.le, h₅⟩ hr
    rcases le_or_gt φ (θ 6) with h₆ | h₆
    · exact hBand 5 ⟨h₅.le, h₆⟩ hr
    rcases le_or_gt φ (θ 7) with h₇ | h₇
    · exact hBand 6 ⟨h₆.le, h₇⟩ hr
    refine hWrap ⟨h₇.le, ?_⟩ hr
    change φ ≤ -(9 * Real.pi / 10) + 2 * Real.pi
    linarith [hp.2, Real.pi_pos]
  intro z
  have he : spectralConeRay ‖z‖ z.arg = z := by
    rw [spectralConeRay, mul_comm I, norm_mul_exp_arg_mul_I]
  rw [← he]
  exact hAll ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩ (norm_nonneg z)

/-- The actual divided Lax frame is the identity plus the full set of oriented
Cauchy integrals on the original physical contour, under its first identity jump. -/
theorem eq_actualDividedCorrection_identity_add_Cauchy {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) (i j : Fin 2) :
    EqOn (fun z => actualKapaevDeformedCorrection a ρ (-6 * (a : ℂ) ^ 2) z i j)
      (fun z => (1 : Mat2) i j + actualDividedCauchySum a ρ (-6 * (a : ℂ) ^ 2) i j z)
      (actualDividedOffSupport a ρ) := by
  obtain ⟨F, hF, hAgree, A, B, hA, hB, hGrowth⟩ :=
    exists_actualDividedEntireRemainder_cubic_growth h hx hZero i j
  obtain ⟨C, hRays⟩ :=
    exists_bound_actualDividedRemainder_on_eight_rays h hx hZero i j hF.continuous hAgree
  have hAll := norm_le_of_eight_ray_bounds hF hA hB hGrowth hRays
  have hBound : Bornology.IsBounded (range F) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hAll z)
  exact eq_actualDividedCorrection_identity_add_Cauchy_of_bounded_remainder h hx hZero i j
    hF hBound hAgree

end WP.Analysis.PainleveKapaevSaddleActual
