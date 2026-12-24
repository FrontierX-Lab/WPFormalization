import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualAngularSpectralTransport
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralConeNormalization

/-! At both relevant angular endpoints the original first column decays
exponentially in a full narrow angular neighbourhood. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveSpectralConeActual

open Complex Filter Matrix Metric Set PainleveKapaevActual PainleveSpectralActual
open PainleveInfinityActual PainleveVerticalActual
open scoped Matrix.Norms.Elementwise Topology

/-- Right multiplication by this projection retains the unchanged first column. -/
def firstSpectralColumn : Mat2 := !![1,0;0,0]

private theorem norm_firstSpectralColumn : ‖firstSpectralColumn‖ ≤ 1 := by
  apply (Matrix.norm_le_iff (by norm_num)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [firstSpectralColumn]

private theorem norm_angularBalance_le {t : ℝ} (ht : 1 ≤ t) : ‖angularBalance t‖ ≤ t := by
  apply (Matrix.norm_le_iff (zero_le_one.trans ht)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [angularBalance, Matrix.diagonal, abs_of_nonneg (zero_le_one.trans ht), ht] <;>
    linarith

private theorem norm_branchGauge_le {z : ℂ} {t : ℝ} (ht : 1 ≤ t) (hz : ‖z‖ = t ^ 2) :
    ‖branchGauge z‖ ≤ 2 * ‖infinityUnit‖ * t := by
  have hT : 0 ≤ t := zero_le_one.trans ht
  have hr : ‖branchRoot z‖ = t := by
    have h := congrArg norm (branchRoot_sq z)
    rw [norm_pow,hz] at h
    nlinarith [norm_nonneg (branchRoot z)]
  have hq := congrArg norm (branchQuarter_sq z)
  rw [norm_pow,hr] at hq
  have hqₙ : 0 ≤ ‖branchQuarter z‖ := norm_nonneg _
  have hq₁ : 1 ≤ ‖branchQuarter z‖ := by nlinarith
  have hqt : ‖branchQuarter z‖ ≤ t := by nlinarith
  let D : Mat2 := !![branchQuarter z,0;0,(branchQuarter z)⁻¹]
  have hD : ‖D‖ ≤ t := by
    apply (Matrix.norm_le_iff hT).mpr
    intro i j
    fin_cases i <;> fin_cases j
    · exact hqt
    · simpa [D] using hT
    · simpa [D] using hT
    · change ‖(branchQuarter z)⁻¹‖ ≤ t
      rw [norm_inv]
      exact (inv_le_one_of_one_le₀ hq₁).trans ht
  calc
    ‖branchGauge z‖ = ‖D * infinityUnit‖ := rfl
    _ ≤ 2 * ‖D‖ * ‖infinityUnit‖ := mat2_norm_mul_le _ _
    _ ≤ 2 * t * ‖infinityUnit‖ := by gcongr
    _ = _ := by ring

private theorem phase_firstSpectralColumn (w : ℂ) :
    phaseDiagonal w * firstSpectralColumn = Complex.exp w • firstSpectralColumn := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal,firstSpectralColumn,Matrix.mul_apply,Fin.sum_univ_two]

/-- A normalized true frame preserves the polynomial gauge bound for each
normalized phase column. -/
private theorem norm_original_projection_of_normalization {F J : Mat2} {z w η : ℂ} {t M : ℝ}
    (ht : 1 ≤ t) (hz : ‖z‖ = t ^ 2) (hJ : ‖J‖ ≤ 1) (hPhase : phaseDiagonal w * J = η • J)
    (hN : ‖branchGaugeInv z * F * phaseDiagonal (-w)‖ ≤ M) :
    ‖angularBalance t * F * J‖ ≤ (16 * ‖infinityUnit‖ * M) * t ^ 2 * ‖η‖ := by
  have hn : z ≠ 0 := by
    intro h
    have e : (0 : ℝ) = t^2 := by simpa [h] using hz
    nlinarith
  let N := branchGaugeInv z * F * phaseDiagonal (-w)
  let D := angularBalance t
  have hF : branchGauge z * N * phaseDiagonal w = F := by
    have hP := (phaseDiagonal_inverse w).2
    have hG := (branchGauge_inverse hn).2
    unfold N
    rw [←mul_assoc (branchGauge z),←mul_assoc (branchGauge z),hG,one_mul,mul_assoc,hP,mul_one]
  have hE : D * F * J = η • (D * (branchGauge z * N) * J) := by
    rw [←hF,mul_assoc D,mul_assoc _ (phaseDiagonal w),hPhase]
    simp only [Matrix.mul_smul,mul_assoc]
  have hDN := mat2_norm_mul_le D (branchGauge z * N)
  have hGN := mat2_norm_mul_le (branchGauge z) N
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hB := norm_branchGauge_le ht hz
  have hA := norm_angularBalance_le ht
  have hM : 0 ≤ M := (norm_nonneg _).trans hN
  calc
    _ = ‖η‖ * ‖D * (branchGauge z * N) * J‖ := by rw [hE,norm_smul]
    _ ≤ ‖η‖ * (2 * ‖D * (branchGauge z * N)‖ * ‖J‖) := by
      gcongr
      exact mat2_norm_mul_le _ _
    _ ≤ ‖η‖ * (2 * (2 * (t * (2 * (2 * ‖infinityUnit‖ * t) * M))) * 1) := by
      gcongr
      · have hGN' : ‖branchGauge z * N‖ ≤ 2 * (2 * ‖infinityUnit‖ * t) * M :=
          hGN.trans (by gcongr)
        exact hDN.trans (by rw [mul_assoc]; gcongr)
    _ = _ := by ring
/-- The first-column part of the exact normalized frame is recovered with
its physical exponential and the polynomial gauge estimate. -/
theorem norm_original_first_column_of_normalization {F : Mat2} {x z : ℂ} {t M : ℝ}
    (ht : 1 ≤ t) (hz : ‖z‖ = t ^ 2)
    (hN : ‖branchGaugeInv z * F * phaseDiagonal (-infinityTheta x z)‖ ≤ M) :
    ‖angularBalance t * F * firstSpectralColumn‖ ≤
      (16 * ‖infinityUnit‖ * M) * t ^ 2 * Real.exp (infinityTheta x z).re := by
  simpa only [Complex.norm_exp] using norm_original_projection_of_normalization ht hz
    norm_firstSpectralColumn (phase_firstSpectralColumn (infinityTheta x z)) hN

/-- The exact right projection onto the second original spectral column. -/
def secondSpectralColumn : Mat2 := !![0,0;0,1]

/-- The second-column estimate uses the opposite physical exponent, in the
normalization of the same original frame. -/
theorem norm_original_second_column_of_normalization {F : Mat2} {x z : ℂ} {t M : ℝ}
    (ht : 1 ≤ t) (hz : ‖z‖ = t ^ 2)
    (hN : ‖branchGaugeInv z * F * phaseDiagonal (-infinityTheta x z)‖ ≤ M) :
    ‖angularBalance t * F * secondSpectralColumn‖ ≤
      (16 * ‖infinityUnit‖ * M) * t ^ 2 * Real.exp (-(infinityTheta x z).re) := by
  have hJ : ‖secondSpectralColumn‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [secondSpectralColumn]
  have hPhase (w : ℂ) : phaseDiagonal w * secondSpectralColumn = Complex.exp (-w) • secondSpectralColumn := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseDiagonal,secondSpectralColumn,Matrix.mul_apply,Fin.sum_univ_two]
  simpa only [Complex.norm_exp,Complex.neg_re] using norm_original_projection_of_normalization ht hz
    hJ (hPhase (infinityTheta x z)) hN

theorem conePhase_zero_re (φ : ℝ) : (conePhase 0 φ).re = 4/5 * Real.cos (5*φ/2) := by
  norm_num [conePhase,coneRootUnit_fifth,Complex.mul_re,Complex.div_re,Complex.div_im,
    Complex.exp_re,Complex.mul_im]

set_option maxHeartbeats 1300000 in
-- The fixed-angle phase estimate uses the exact analytic complex powers and the real cosine.
/-- The physical phase is strictly negative on a neighbourhood of each
asymptotic direction, including for small values of its original perturbation. -/
theorem exists_conePhase_re_negative_near_endpoint (direction : ℝ) (hD : |direction| = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (e : ℂ) (φ : ℝ), ‖e‖ < ε →
      |φ - direction * (2 * Real.pi / 5)| < ε → (conePhase e φ).re < -(1/2 : ℝ) := by
  let θ := direction * (2 * Real.pi / 5)
  let f (φ : ℝ) := (conePhase 0 φ).re
  have hf : Continuous f := by
    have heq : f = (fun φ : ℝ => 4/5 * Real.cos (5*φ/2)) := funext conePhase_zero_re
    rw [heq]
    fun_prop
  have h0 : f θ < -(3/5 : ℝ) := by
    change (conePhase 0 θ).re < -(3/5 : ℝ)
    rw [conePhase_zero_re,show 5*θ/2 = direction*Real.pi by dsimp [θ]; ring]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hD with rfl|rfl <;> norm_num
  have hN : ∀ᶠ φ in 𝓝 θ, f φ < -(3/5 : ℝ) := hf.continuousAt.eventually_lt_const h0
  obtain ⟨ρ,hρ,hBall⟩ := eventually_nhds_iff_ball.mp hN
  refine ⟨min ρ (1/10), lt_min hρ (by norm_num), ?_⟩
  intro e φ he hφ
  have hB : φ ∈ Metric.ball θ ρ := by
    rw [Metric.mem_ball,Real.dist_eq]
    exact hφ.trans_le (min_le_left _ _)
  have hp : f φ < -(3/5 : ℝ) := hBall φ hB
  have he' : ‖e‖ < 1/10 := he.trans_le (min_le_right _ _)
  have hNorm : (e * coneRootUnit φ).re ≤ ‖e‖ := by
    have h := Complex.re_le_norm (e * coneRootUnit φ)
    rwa [norm_mul,coneRootUnit_norm,mul_one] at h
  have hEq : (conePhase e φ).re = f φ + (e * coneRootUnit φ).re := by
    simp [f,conePhase,Complex.add_re]
  rw [hEq]
  linarith

#print axioms norm_original_first_column_of_normalization
#print axioms norm_original_second_column_of_normalization
#print axioms exists_conePhase_re_negative_near_endpoint

end WP.Analysis.PainleveSpectralConeActual
