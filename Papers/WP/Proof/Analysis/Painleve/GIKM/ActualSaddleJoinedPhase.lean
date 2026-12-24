import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleRayJoin
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A joined physical saddle path with a single quantitative phase estimate. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set PainleveSpectralConeActual

/-- The original positive deformation scaling in the phase estimate. -/
def saddleVolterraScale (a : ℝ) : ℝ := a ^ 2 * Real.sqrt a

/-- The radial continuation keeps the scaled speed proportional to the radius's square root. -/
def saddleJoinedRadius (a Q R t : ℝ) : ℝ := a * (Real.sqrt R + (t - Q)) ^ 2

/-- One actual saddle arm followed by its original interior ray. -/
def saddleJoinedPath (a Q θ R σ t : ℝ) : ℂ :=
  if t ≤ Q then saddleContour a (-σ * t)
  else spectralConeRay (saddleJoinedRadius a Q R t) (σ * θ)

private theorem branch_shiftPositiveRe {a r φ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hφ : |φ| < 2 * Real.pi / 5) : spectralConeRay r φ + 2 * (a : ℂ) ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hφ
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simp [spectralConeRay, Complex.exp_re, Complex.mul_re]
  positivity

private theorem kapaevG_radial_hasDerivAt {a r φ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hφ : |φ| < 2 * Real.pi / 5) :
    HasDerivAt (fun s : ℝ => kapaevG a (spectralConeRay s φ))
      (deriv (fun s : ℝ => kapaevG a (spectralConeRay s φ)) r) r := by
  have hLine : HasDerivAt (fun s : ℝ => spectralConeRay s φ) (exp (I * (φ : ℂ))) r :=
    (Complex.ofRealCLM.hasDerivAt.mul_const _).congr_deriv (one_mul _)
  have h := (kapaevG_hasDerivAt_saddle a (branch_shiftPositiveRe ha hr hφ)).scomp r hLine
  exact h.differentiableAt.hasDerivAt

private theorem saddleJoinedRadius_hasDerivAt (a Q R t : ℝ) :
    HasDerivAt (saddleJoinedRadius a Q R) (2 * a * (Real.sqrt R + (t - Q))) t := by
  unfold saddleJoinedRadius
  apply (((((hasDerivAt_id t).sub_const Q).const_add (Real.sqrt R)).pow 2).const_mul a).congr_deriv
  simp
  ring

private theorem saddleJoinedRadius_phase_hasDerivAt {a Q R φ t : ℝ}
    (ha : 0 < a) (hR : 24 ≤ R) (ht : Q ≤ t) (hφ : |φ| < 2 * Real.pi / 5) :
    HasDerivAt (fun s => (kapaevG a (spectralConeRay (saddleJoinedRadius a Q R s) φ)).re)
      ((deriv (fun s : ℝ => kapaevG a (spectralConeRay s φ)) (saddleJoinedRadius a Q R t)).re *
        (2 * a * (Real.sqrt R + (t - Q)))) t := by
  have hRt : 0 < saddleJoinedRadius a Q R t := by
    unfold saddleJoinedRadius
    exact mul_pos ha (sq_pos_of_pos (add_pos_of_pos_of_nonneg
      (Real.sqrt_pos.mpr (by linarith)) (sub_nonneg.mpr ht)))
  have hG := (kapaevG_radial_hasDerivAt ha hRt hφ).scomp t (saddleJoinedRadius_hasDerivAt a Q R t)
  have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hG
  apply hRe.congr_deriv
  rw [Algebra.smul_def]
  change (((2 * a * (Real.sqrt R + (t - Q)) : ℝ) : ℂ) *
    deriv (fun s : ℝ => kapaevG a (spectralConeRay s φ)) (saddleJoinedRadius a Q R t)).re = _
  rw [Complex.re_ofReal_mul, mul_comm]

private theorem saddleJoinedRadius_phase_derivative_bound {a Q R φ t : ℝ}
    (ha : 0 < a) (hQ : 0 ≤ Q) (hR : 24 ≤ R) (hQ' : Q ≤ Real.sqrt R) (ht : Q ≤ t)
    (hφ : |φ| < 2 * Real.pi / 5) (hc : Real.cos (5 * φ / 2) ≤ -(1 / 2)) :
    deriv (fun s => (kapaevG a (spectralConeRay (saddleJoinedRadius a Q R s) φ)).re) t ≤
      -saddleVolterraScale a * t ^ 4 := by
  let u := Real.sqrt R + (t - Q)
  let r := saddleJoinedRadius a Q R t
  have hU : Real.sqrt R ≤ u := by dsimp [u]; linarith
  have ht₀ : 0 ≤ t := hQ.trans ht
  have hU₀ : 0 ≤ u := (Real.sqrt_nonneg R).trans hU
  have hU_t : t ≤ u := by dsimp [u]; linarith
  have hr : r = a * u ^ 2 := rfl
  have hScale : 24 * a ≤ r := by
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg R) hU 2
    rw [Real.sq_sqrt (by linarith : 0 ≤ R)] at hSq
    rw [hr, mul_comm (24 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hR.trans hSq) ha.le
  have hRoot : Real.sqrt r = Real.sqrt a * u := by
    rw [hr, Real.sqrt_mul ha.le, Real.sqrt_sq hU₀]
  rw [(saddleJoinedRadius_phase_hasDerivAt ha hR ht hφ).deriv]
  calc
    _ ≤ (-(r * Real.sqrt r) / 2) * (2 * a * u) :=
      mul_le_mul_of_nonneg_right (kapaevG_radial_derivative_re_le ha hScale hφ hc) (by positivity)
    _ = -saddleVolterraScale a * u ^ 4 := by rw [hRoot, hr, saddleVolterraScale]; ring
    _ ≤ _ := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ ht₀ hU_t 4) (by
      exact neg_nonpos.mpr (by unfold saddleVolterraScale; positivity))

private theorem saddleJoinedRadius_phase_secant {a Q R φ t s : ℝ}
    (ha : 0 < a) (hQ : 0 ≤ Q) (hR : 24 ≤ R) (hQ' : Q ≤ Real.sqrt R) (ht : Q ≤ t)
    (hts : t ≤ s) (hφ : |φ| < 2 * Real.pi / 5) (hc : Real.cos (5 * φ / 2) ≤ -(1 / 2)) :
    saddleVolterraScale a * t ^ 4 * (s - t) ≤
      (kapaevG a (spectralConeRay (saddleJoinedRadius a Q R t) φ)).re -
        (kapaevG a (spectralConeRay (saddleJoinedRadius a Q R s) φ)).re := by
  let A := saddleVolterraScale a * t ^ 4
  let F := fun w => (kapaevG a (spectralConeRay (saddleJoinedRadius a Q R w) φ)).re
  let f := fun w => F w + A * w
  have hDeriv (w : ℝ) (hw : t ≤ w) : HasDerivAt f (deriv F w + A) w := by
    have h := saddleJoinedRadius_phase_hasDerivAt ha hR (ht.trans hw) hφ
    exact h.differentiableAt.hasDerivAt.add ((hasDerivAt_id w).const_mul A |>.congr_deriv (mul_one _))
  have hAnti : AntitoneOn f (Ici t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t)
    · intro w hw
      exact (hDeriv w hw).continuousAt.continuousWithinAt
    · intro w hw
      exact (hDeriv w (interior_subset hw)).differentiableAt.differentiableWithinAt
    · intro w hw
      have htw : t ≤ w := interior_subset hw
      rw [(hDeriv w htw).deriv]
      have h := saddleJoinedRadius_phase_derivative_bound ha hQ hR hQ' (ht.trans htw) hφ hc
      have hPow := pow_le_pow_left₀ (hQ.trans ht) htw 4
      have hM := mul_le_mul_of_nonneg_left hPow (show 0 ≤ saddleVolterraScale a by
        unfold saddleVolterraScale; positivity)
      change deriv F w ≤ -saddleVolterraScale a * w ^ 4 at h
      dsimp only [A]
      linarith only [h, hM]
  have h := hAnti (mem_Ici.mpr (le_refl t)) (mem_Ici.mpr hts) hts
  dsimp only [f, A, F] at h
  linarith only [h, show saddleVolterraScale a * t ^ 4 * (s - t) =
    saddleVolterraScale a * t ^ 4 * s - saddleVolterraScale a * t ^ 4 * t by ring]

/-- The whole joined original path has one fourth-power secant estimate from either arm. -/
theorem saddleJoinedPath_phase_secant {a Q θ R σ t s : ℝ} (ha : 0 < a)
    (hQ : 1 ≤ Q) (hR : 24 ≤ R) (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi / 5)
    (hc : Real.cos (5 * θ / 2) ≤ -(1 / 2)) (hSqrt : Q ≤ Real.sqrt R)
    (hJoin : spectralConeRay R θ = saddleContour 1 (-Q))
    (hσ : σ = 1 ∨ σ = -1) (ht : 1 ≤ t) (hts : t ≤ s) :
    saddleVolterraScale a * t ^ 4 * (s - t) ≤
      (kapaevG a (saddleJoinedPath a Q θ R σ t)).re -
        (kapaevG a (saddleJoinedPath a Q θ R σ s)).re := by
  have hDir : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have hAbs : |σ * θ| < 2 * Real.pi / 5 := by rw [abs_mul, hDir, one_mul, abs_of_pos hθ]; exact hθ'
  have hCos : Real.cos (5 * (σ * θ) / 2) ≤ -(1 / 2) := by
    rcases hσ with rfl | rfl
    · simpa only [one_mul] using hc
    · rwa [neg_one_mul, mul_neg, neg_div, Real.cos_neg]
  have hEq : saddleContour a (-σ * Q) = spectralConeRay (saddleJoinedRadius a Q R Q) (σ * θ) := by
    have hScaled := saddleContour_radial_join_scale hJoin a
    unfold saddleJoinedRadius
    rw [sub_self, add_zero, Real.sq_sqrt (by linarith)]
    rcases hσ with rfl | rfl
    · simpa only [one_mul, neg_one_mul] using hScaled.1.symm
    · simpa only [neg_neg, one_mul, neg_one_mul] using hScaled.2.symm
  have hRadial (w : ℝ) (hw : Q ≤ w) :
      saddleJoinedPath a Q θ R σ w = spectralConeRay (saddleJoinedRadius a Q R w) (σ * θ) := by
    rcases eq_or_lt_of_le hw with rfl | hlt
    · rw [saddleJoinedPath, ite_eq_left le_rfl, hEq]
    · exact ite_eq_right hlt.not_ge
  have hScale : saddleVolterraScale a ≤ (288 / 5 : ℝ) * saddleScale a := by
    have hRoot : Real.sqrt a ≤ Real.sqrt (3 * a) := Real.sqrt_le_sqrt (by linarith)
    have h := mul_le_mul_of_nonneg_left hRoot (sq_nonneg a)
    have hp : 0 ≤ saddleScale a := by unfold saddleScale; positivity
    dsimp only [saddleVolterraScale, saddleScale] at *
    linarith only [h, hp]
  have hArm (q w : ℝ) (hq : 1 ≤ q) (hqw : q ≤ w) (hw : w ≤ Q) :
      saddleVolterraScale a * q ^ 4 * (w - q) ≤
        (kapaevG a (saddleJoinedPath a Q θ R σ q)).re -
          (kapaevG a (saddleJoinedPath a Q θ R σ w)).re := by
    rw [saddleJoinedPath, ite_eq_left (hqw.trans hw), saddleJoinedPath, ite_eq_left hw]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScale (by positivity))
      (sub_nonneg.mpr hqw)).trans (kapaevG_saddle_arm_steepest_secant ha (zero_le_one.trans hq) hqw hσ')
  have hRad (q w : ℝ) (hq : Q ≤ q) (hqw : q ≤ w) :
      saddleVolterraScale a * q ^ 4 * (w - q) ≤
        (kapaevG a (saddleJoinedPath a Q θ R σ q)).re -
          (kapaevG a (saddleJoinedPath a Q θ R σ w)).re := by
    rw [hRadial q hq, hRadial w (hq.trans hqw)]
    exact saddleJoinedRadius_phase_secant ha (zero_le_one.trans hQ) hR hSqrt hq hqw hAbs hCos
  by_cases hs : s ≤ Q
  · exact hArm t s ht hts hs
  · have hQs : Q ≤ s := le_of_not_ge hs
    by_cases hQt : Q ≤ t
    · exact hRad t s hQt hts
    · have htQ : t ≤ Q := le_of_not_ge hQt
      have h₁ := hArm t Q ht htQ le_rfl
      have h₂ := hRad Q s le_rfl hQs
      have hscl : 0 ≤ saddleVolterraScale a := by unfold saddleVolterraScale; positivity
      have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ht) htQ 4) hscl
      have h₃ := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hQs)
      linarith only [h₁, h₂, h₃, show saddleVolterraScale a * t ^ 4 * (s - t) =
        saddleVolterraScale a * t ^ 4 * (Q - t) + saddleVolterraScale a * t ^ 4 * (s - Q) by ring]

end WP.Analysis.PainleveKapaevSaddleActual
