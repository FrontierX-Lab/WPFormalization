import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedRemainderSpectralRay
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDeformedSpectralRaySectors

/-! Eight physical rays inside the original normalized angular intervals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveKapaevActual PainleveInfinityActual
open PainleveSpectralConeActual PainleveVerticalActual
open scoped Topology Matrix.Norms.Elementwise

/-- Directions for which the selected original Lax member has an interior normalization. -/
def actualDividedRemainderRayAngle : Fin 8 → ℝ :=
  ![-(9 * Real.pi / 10), -(3 * Real.pi / 5), -(3 * Real.pi / 10), -(Real.pi / 10),
    Real.pi / 10, 3 * Real.pi / 10, 3 * Real.pi / 5, 9 * Real.pi / 10]

private def selectedSector : Fin 8 → Fin 5 := ![3, 4, 0, 0, 0, 0, 1, 2]

private theorem angleBounds (j : Fin 8) :
    actualDividedRemainderRayAngle j ∈ Ioo (-Real.pi) Real.pi := by
  fin_cases j <;> constructor <;> norm_num [actualDividedRemainderRayAngle] <;>
    linarith [Real.pi_pos]

private theorem actualRays_sector {a : ℝ} (ha : 0 < a) (j : Fin 8) :
    ∀ᶠ r : ℝ in atTop, spectralConeRay r (actualDividedRemainderRayAngle j) ∈
      kapaevDeformedSpectralSector a (selectedSector j) := by
  have h₁ := eventually_actualSpectralRay_sector_zero ha
    (θ := Real.pi / 10) (by positivity) (by linarith [Real.pi_pos])
  have h₃ := eventually_actualSpectralRay_sector_zero ha
    (θ := 3 * Real.pi / 10) (by positivity) (by linarith [Real.pi_pos])
  have h₆ := eventually_actualSpectralRay_sector_one_four ha
    (θ := 3 * Real.pi / 5) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h₉ := eventually_actualSpectralRay_sector_two_three ha
    (θ := 9 * Real.pi / 10) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  fin_cases j <;> dsimp only [actualDividedRemainderRayAngle, selectedSector, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_succ]
  · exact h₉.2
  · exact h₆.2
  · exact h₃.2
  · exact h₁.2
  · exact h₁.1
  · exact h₃.1
  · exact h₆.1
  · exact h₉.1

private theorem cos_ne_zero_of_between_quadrant_limits {θ : ℝ}
    (hL : -Real.pi / 2 < θ) (hR : θ < Real.pi + Real.pi / 2) (hne : θ ≠ Real.pi / 2) :
    Real.cos θ ≠ 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩).ne'
  · exact (Real.cos_neg_of_pi_div_two_lt_of_lt h hR).ne

private theorem actualRays_not_parallel (j : Fin 8) :
    let θ := actualDividedRemainderRayAngle j
    Real.sin θ ≠ 0 ∧ Real.sqrt 3 * Real.cos θ + Real.sin θ ≠ 0 ∧
      Real.sqrt 3 * Real.cos θ - Real.sin θ ≠ 0 := by
  let θ := actualDividedRemainderRayAngle j
  have hNZ : θ ≠ 0 := by
    fin_cases j <;> norm_num [θ, actualDividedRemainderRayAngle] <;> linarith [Real.pi_pos]
  have hA : 0 < |θ| := abs_pos.mpr hNZ
  have hB : |θ| < Real.pi := abs_lt.mpr (angleBounds j)
  have h₁ : |θ| ≠ Real.pi / 3 := by
    fin_cases j <;> dsimp [θ, actualDividedRemainderRayAngle] <;>
      (first | rw [abs_of_pos (by positivity)] | rw [abs_of_neg (by linarith [Real.pi_pos])]) <;>
      linarith [Real.pi_pos]
  have h₂ : |θ| ≠ 2 * Real.pi / 3 := by
    fin_cases j <;> dsimp [θ, actualDividedRemainderRayAngle] <;>
      (first | rw [abs_of_pos (by positivity)] | rw [abs_of_neg (by linarith [Real.pi_pos])]) <;>
      linarith [Real.pi_pos]
  have hSin : Real.sin |θ| ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hA hB).ne'
  have hUp : Real.sqrt 3 * Real.cos |θ| + Real.sin |θ| ≠ 0 := by
    rw [spectral_upper_line_slope]
    exact mul_ne_zero (by norm_num) (cos_ne_zero_of_between_quadrant_limits
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by intro e; apply h₂; linarith))
  have hLow : Real.sqrt 3 * Real.cos |θ| - Real.sin |θ| ≠ 0 := by
    rw [spectral_lower_line_slope]
    exact mul_ne_zero (by norm_num) (cos_ne_zero_of_between_quadrant_limits
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by intro e; apply h₁; linarith))
  change Real.sin θ ≠ 0 ∧ _ ∧ _
  rcases le_or_gt 0 θ with h | h
  · rw [abs_of_nonneg h] at hSin hUp hLow
    exact ⟨hSin, hUp, hLow⟩
  · simp only [abs_of_neg h, Real.sin_neg, Real.cos_neg] at hSin hUp hLow
    exact ⟨neg_ne_zero.mp hSin, by simpa only [sub_neg_eq_add] using hLow,
      by simpa only [sub_eq_add_neg] using hUp⟩

private theorem actualRays_geometry {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (j : Fin 8) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ r : ℝ in atTop,
      spectralConeRay r (actualDividedRemainderRayAngle j) ∈ actualDividedOffSupport a ρ ∧
        ∀ k : Fin 5, ∀ w ∈ actualDividedComponentSupport a ρ k,
          d * r ≤ ‖w - spectralConeRay r (actualDividedRemainderRayAngle j)‖ := by
  let θ := actualDividedRemainderRayAngle j
  have hθ := angleBounds j
  have hθ' : θ ∈ Ioc (-Real.pi) Real.pi := ⟨hθ.1, hθ.2.le⟩
  obtain ⟨hs, hU, hL⟩ := actualRays_not_parallel j
  apply exists_actualDividedSpectralRay_geometry h hs hU hL
  · intro hE
    have he : spectralConeRay 1 (2 * Real.pi / 5) = spectralConeRay 1 θ := by
      simpa only [spectralConeRay, ofReal_one, one_mul] using hE
    have hA := congrArg Complex.arg he
    rw [arg_spectralRay zero_lt_one ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      arg_spectralRay zero_lt_one hθ'] at hA
    fin_cases j <;> norm_num [θ, actualDividedRemainderRayAngle] at hA <;>
      linarith [Real.pi_pos]
  · intro hE
    have he : spectralConeRay 1 (-2 * Real.pi / 5) = spectralConeRay 1 θ := by
      simpa only [spectralConeRay, ofReal_one, one_mul] using hE
    have hA := congrArg Complex.arg he
    rw [arg_spectralRay zero_lt_one ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      arg_spectralRay zero_lt_one hθ'] at hA
    fin_cases j <;> norm_num [θ, actualDividedRemainderRayAngle] at hA <;>
      linarith [Real.pi_pos]

private theorem actualRays_first_coefficient {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) (j : Fin 8) :
    ∃ D : Mat2, Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) (actualDividedRemainderRayAngle j)
      branchRoot z • (branchGaugeInv z * actualCyclicUpperFrame
        (kapaevDeformedFrameIndex (selectedSector j)) x z *
          phaseDiagonal (-infinityTheta x z) - 1)) atTop (𝓝 D) := by
  have hθ : actualDividedRemainderRayAngle j ∈ Ioc (-Real.pi) Real.pi :=
    ⟨(angleBounds j).1, (angleBounds j).2.le⟩
  have h₁ : Real.pi / 10 ∈ Icc (Real.pi / 20) (2 * Real.pi / 5 - Real.pi / 20) := by
    constructor <;> linarith [Real.pi_pos]
  have h₂ : Real.pi / 5 ∈ Icc (Real.pi / 20) (2 * Real.pi / 5 - Real.pi / 20) := by
    constructor <;> linarith [Real.pi_pos]
  have h₃ : 3 * Real.pi / 10 ∈ Icc (Real.pi / 20) (2 * Real.pi / 5 - Real.pi / 20) := by
    constructor <;> linarith [Real.pi_pos]
  fin_cases j
  · exact exists_actualCyclicUpperFrame_first_coefficient hx 3 h₃ hθ
      (by simp [actualDividedRemainderRayAngle, kapaevSpectralAngle]; ring)
  · exact exists_actualCyclicUpperFrame_first_coefficient hx 2 h₂ hθ
      (by simp [actualDividedRemainderRayAngle, kapaevSpectralAngle]; ring)
  · exact exists_actualCyclicUpperFrame_zero_lower_first_coefficient hx hZero h₃
  · exact exists_actualCyclicUpperFrame_zero_lower_first_coefficient hx hZero h₁
  · exact exists_actualCyclicUpperFrame_first_coefficient hx 0 h₁ hθ
      (by simp [actualDividedRemainderRayAngle, kapaevSpectralAngle])
  · exact exists_actualCyclicUpperFrame_first_coefficient hx 0 h₃ hθ
      (by simp [actualDividedRemainderRayAngle, kapaevSpectralAngle])
  · exact exists_actualCyclicUpperFrame_first_coefficient hx (-1) h₂ hθ
      (by simp [actualDividedRemainderRayAngle, kapaevSpectralAngle]; ring)
  · exact exists_actualCyclicUpperFrame_first_coefficient hx (-2) h₁ hθ
      (by simp [actualDividedRemainderRayAngle, kapaevSpectralAngle]; ring)

/-- The actual entire Cauchy remainder is bounded along all eight normalized rays. -/
theorem exists_bound_actualDividedRemainder_on_eight_rays {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) (i j : Fin 2)
    {F : ℂ → ℂ} (hF : Continuous F)
    (hAgree : EqOn F (fun z => actualKapaevDeformedCorrection a ρ (-6 * (a : ℂ) ^ 2) z i j -
      actualDividedCauchySum a ρ (-6 * (a : ℂ) ^ 2) i j z) (actualDividedOffSupport a ρ)) :
    ∃ C : ℝ, ∀ k : Fin 8, ∀ r ≥ (0 : ℝ), ‖F (spectralConeRay r (actualDividedRemainderRayAngle k))‖ ≤ C := by
  have hB (k : Fin 8) : ∃ C : ℝ, ∀ r ≥ (0 : ℝ),
      ‖F (spectralConeRay r (actualDividedRemainderRayAngle k))‖ ≤ C := by
    obtain ⟨d, hd, hGeom⟩ := actualRays_geometry h k
    obtain ⟨D, hFirst⟩ := actualRays_first_coefficient hx hZero k
    exact exists_bound_actualDividedRemainder_on_normalized_ray h hx hZero i j hF hAgree
      (angleBounds k) (actualRays_sector h.positiveScale k) hd hGeom hFirst
  choose C hC using hB
  let B := ∑ k, max 0 (C k)
  refine ⟨B, fun k r hr => (hC k r hr).trans ((le_max_right (0 : ℝ) (C k)).trans ?_)⟩
  exact Finset.single_le_sum (f := fun l => max 0 (C l)) (fun _ _ => le_max_left _ _)
    (Finset.mem_univ k)

end WP.Analysis.PainleveKapaevSaddleActual
