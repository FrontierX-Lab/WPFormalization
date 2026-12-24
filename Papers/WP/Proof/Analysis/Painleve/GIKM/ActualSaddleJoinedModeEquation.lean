import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleJoinedSpeed
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModeFrameEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModeTailAdmissibility

/-! The actual original recessive columns on the two joined physical arms. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveInfinityActual PainleveKapaevActual
open PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual
open scoped Topology Matrix.Norms.Elementwise

theorem saddleJoinedPath_shift_mem_slit {a Q θ R σ t : ℝ} (ha : 0 < a)
    (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi / 5) (hσ : σ = 1 ∨ σ = -1) :
    saddleJoinedPath a Q θ R σ t + 2 * (a : ℂ) ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  by_cases ht : t ≤ Q
  · rw [saddleJoinedPath, ite_eq_left ht]
    have h := saddleContour_re_lower ha (-σ * t)
    simp only [add_re, Complex.mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero]
    linarith
  · rw [saddleJoinedPath, ite_eq_right ht]
    have hCos : 0 < Real.cos (σ * θ) := by
      rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, Real.cos_neg] <;>
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hRadius : 0 ≤ saddleJoinedRadius a Q R t := by unfold saddleJoinedRadius; positivity
    simp [spectralConeRay, Complex.exp_re, Complex.mul_re]
    positivity

/-- The first original normalized spectral column, retaining the actual upper or lower frame. -/
def originalSaddleJoinedMatrix (a Q θ R σ t : ℝ) : Mat2 :=
  let x := -6 * (a : ℂ) ^ 2
  let z := saddleJoinedPath a Q θ R σ t
  let F := if σ = 1 then actualEntireMatrix 0 x else actualLowerEntireMatrix 0 x
  exp (-kapaevG a z) • (actualSaddleSpectralModeFrameInv 0 a z * F z)

/-- Phase and residual coefficient readouts use the same original right velocity at the join. -/
def originalSaddleJoinedPhaseDerivative (a Q θ R σ t : ℝ) : ℂ :=
  saddleJoinedVelocity a Q θ R σ t * saddleSpectralModelEigenvalue a (saddleJoinedPath a Q θ R σ t)

def originalSaddleJoinedResidual (a Q θ R σ t : ℝ) : Mat2 :=
  saddleJoinedVelocity a Q θ R σ t • originalSaddleModeResidual a (saddleJoinedPath a Q θ R σ t)

/-- The exact original phase has the literal derivative along the physical joined path. -/
theorem originalSaddleJoined_phase_hasDerivWithinAt {a Q θ R σ t : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi / 5) (hσ : σ = 1 ∨ σ = -1)
    (hJoin : spectralConeRay R θ = saddleContour 1 (-Q)) :
    HasDerivWithinAt (fun s => kapaevG a (saddleJoinedPath a Q θ R σ s))
      (originalSaddleJoinedPhaseDerivative a Q θ R σ t) (Ici t) t := by
  have hz := saddleJoinedPath_shift_mem_slit (Q := Q) (R := R) (t := t) ha hθ hθ' hσ
  exact (kapaevG_hasDerivAt_saddle a hz).scomp_hasDerivWithinAt t
    (saddleJoinedPath_hasDerivWithinAt hR hJoin hσ)

/-- The original physical normalized columns satisfy the same true phase and residual equation. -/
theorem eventually_originalSaddleJoined_matrix_hasDerivWithinAt {Q θ R σ : ℝ}
    (hR : 24 ≤ R) (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi / 5) (hσ : σ = 1 ∨ σ = -1)
    (hSqrt : Q ≤ Real.sqrt R) (hJoin : spectralConeRay R θ = saddleContour 1 (-Q)) :
    ∀ᶠ a : ℝ in atTop, ∀ t : ℝ, 1 ≤ t →
      let N := originalSaddleJoinedMatrix a Q θ R σ
      let G' := originalSaddleJoinedPhaseDerivative a Q θ R σ t
      let W := originalSaddleJoinedResidual a Q θ R σ t
      HasDerivWithinAt N ((G' • (sigma3 - 1) + W) * N t) (Ici t) t := by
  filter_upwards [eventually_original_joined_tail_admissibility (θ := θ) hR hSqrt hσ,
    eventually_gt_atTop (0 : ℝ)] with a hData ha t ht
  let x := -6 * (a : ℂ) ^ 2
  let Z := saddleJoinedPath a Q θ R σ
  let F := if σ = 1 then actualEntireMatrix 0 x else actualLowerEntireMatrix 0 x
  let velocity := saddleJoinedVelocity a Q θ R σ t
  let δ := saddleSpectralModelEigenvalue a (Z t)
  let W := originalSaddleModeResidual a (Z t)
  have hz := saddleJoinedPath_shift_mem_slit (Q := Q) (R := R) (t := t) ha hθ hθ' hσ
  have hA := (saddleJoinedPath_turning_gaps (Q := Q) (θ := θ) ha hR hSqrt hσ ht).1
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have ha' : Z t - (a : ℂ) ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < (a / 2) * t ^ 2).trans_le hA)
  obtain ⟨hY, hS, _, _⟩ := hData t ht
  have hy : Z t - actualKapaevY 0 x ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < (a / 4) * t ^ 2).trans_le hY)
  have hs : 1 + saddleSpectralDiscriminantError 0 a / δ ^ 2 ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hS))
  have hF : HasDerivAt F (actualLaxA 0 (Z t) x * F (Z t)) (Z t) := by
    by_cases hSig : σ = 1
    · simpa only [F, ite_eq_left hSig] using actualEntireMatrix_hasDerivAt 0 x (Z t)
    · simpa only [F, ite_eq_right hSig] using actualLowerEntireMatrix_hasDerivAt 0 x (Z t)
  have h := original_saddleExactModeFrame_normalized_equation 0 a hz ha' hy hs hF
  have hP := h.scomp_hasDerivWithinAt t
    (saddleJoinedPath_hasDerivWithinAt (by linarith : 0 ≤ R) hJoin hσ)
  apply hP.congr_deriv
  change velocity • ((δ • (sigma3 - 1) + W) * originalSaddleJoinedMatrix a Q θ R σ t) =
    ((velocity * δ) • (sigma3 - 1) + velocity • W) * originalSaddleJoinedMatrix a Q θ R σ t
  rw [← Matrix.smul_mul, smul_add, smul_smul]

end WP.Analysis.PainleveKapaevSaddleActual
