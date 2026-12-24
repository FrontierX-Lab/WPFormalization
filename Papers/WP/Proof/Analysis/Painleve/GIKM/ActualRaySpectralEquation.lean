import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualRayTailDifferentiation

/-! Actual same-A spectral ODE on the positive ray, from the NEW fixed point's true ODE. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveRayColumnActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainleveRayActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma mat2_hasDerivAt_comp_ofReal {F : ℂ → Mat2} {D : Mat2} {r : ℝ}
    (hF : HasDerivAt F D (r : ℂ)) : HasDerivAt (fun s : ℝ => F s) D r := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using
    hF.scomp r Complex.ofRealCLM.hasDerivAt

lemma mat2_vec_hasDerivAt_real {F : ℝ → Mat2} {v : ℝ → Vec2} {D : Mat2} {w : Vec2} {r : ℝ}
    (hF : HasDerivAt F D r) (hv : HasDerivAt v w r) :
    HasDerivAt (fun s => F s *ᵥ v s) (D *ᵥ v r + F r *ᵥ w) r := by
  apply hasDerivAt_pi.mpr
  intro i
  have hf a b := hasDerivAt_pi.mp (hasDerivAt_pi.mp hF a) b
  have hvec j := hasDerivAt_pi.mp hv j
  convert! ((hf i 0).mul (hvec 0)).add ((hf i 1).mul (hvec 1)) using 1
  · funext s
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply]
    ring

def actualGF (k : ℤ) (x lam : ℂ) : Mat2 := branchGauge lam * infinityF5 k x lam

def actualGFDerivative (k : ℤ) (x lam : ℂ) : Mat2 :=
  deriv branchGauge lam * infinityF5 k x lam + branchGauge lam * infinityF5Derivative k x lam

lemma actualGF_hasDerivAt (k : ℤ) (x : ℂ) {lam : ℂ} (hslit : lam ∈ slitPlane) :
    HasDerivAt (actualGF k x) (actualGFDerivative k x lam) lam :=
  mat2_hasDerivAt_mul (branchGauge_hasDerivAt hslit).differentiableAt.hasDerivAt
    (infinityF5_hasDerivAt k x hslit)

/-- This exact identity uses actual F5/R5 inverses; no desired solution occurs as input. -/
lemma actualGF_normal_form {k : ℤ} {x lam : ℂ} (hslit : lam ∈ slitPlane)
    (hdet : Matrix.det (infinityF5 k x lam) ≠ 0) :
    actualLaxA k lam x * actualGF k x lam = actualGFDerivative k x lam +
      actualGF k x lam * ((2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3 +
        infinityR5 k x lam) := by
  have hAG : actualLaxA k lam x * branchGauge lam = deriv branchGauge lam +
      branchGauge lam * branchCoefficient k x lam := by
    have hh := congrArg (fun M => branchGauge lam * M)
      (actual_branch_gauge_coefficient k x hslit)
    simp only [mul_sub, ← mul_assoc, (branchGauge_inverse (slitPlane_ne_zero hslit)).2,
      one_mul] at hh
    calc
      _ = (actualLaxA k lam x * branchGauge lam - deriv branchGauge lam) +
          deriv branchGauge lam := by abel
      _ = _ := by rw [hh]; abel
  have hFE : infinityF5 k x lam * infinityR5 k x lam = infinityE5 k x lam := by
    rw [infinityR5, ← mul_assoc, (infinityF5Inv_inverse hdet).2, one_mul]
  have hE : branchCoefficient k x lam * infinityF5 k x lam - infinityF5Derivative k x lam =
      infinityF5 k x lam * ((2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3) +
        infinityE5 k x lam := by
    unfold infinityE5
    abel
  calc
    _ = (deriv branchGauge lam + branchGauge lam * branchCoefficient k x lam) *
        infinityF5 k x lam := by rw [actualGF, ← mul_assoc, hAG]
    _ = actualGFDerivative k x lam + branchGauge lam *
        (branchCoefficient k x lam * infinityF5 k x lam - infinityF5Derivative k x lam) := by
      unfold actualGFDerivative
      noncomm_ring
    _ = actualGFDerivative k x lam + branchGauge lam *
        (infinityF5 k x lam * ((2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3) +
          infinityE5 k x lam) := by rw [hE]
    _ = actualGFDerivative k x lam + branchGauge lam *
        (infinityF5 k x lam * ((2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3) +
          infinityF5 k x lam * infinityR5 k x lam) := by rw [hFE]
    _ = _ := by unfold actualGF; noncomm_ring

def actualSpectralRay (k : ℤ) (x : ℂ) (r : ℝ) : Vec2 :=
  Complex.exp (-infinityTheta x r) • (actualGF k x (r : ℂ) *ᵥ actualRayColumn k x r)

lemma rayNegativeDiagonal_split (x : ℂ) (r : ℝ) :
    rayNegativeDiagonal x r = rayPhaseDerivative x r • (1 : Mat2) +
      rayPhaseDerivative x r • sigma3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rayNegativeDiagonal, sigma3]
  ring

/-- The newly constructed fixed point really produces a same-actual-A ray solution. -/
theorem actualSpectralRay_hasDerivAt {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x < r) :
    HasDerivAt (actualSpectralRay k x)
      (actualLaxA k (r : ℂ) x *ᵥ actualSpectralRay k x r) r := by
  have hr0 := (rayRadius_pos k x).trans hr
  have hslit := real_ray_slit hr0
  have hH := mat2_hasDerivAt_comp_ofReal (actualGF_hasDerivAt k x hslit)
  have hz := actualRayColumn_hasDerivAt hr
  have hCore := mat2_vec_hasDerivAt_real hH hz
  have he := (rayTheta_complex_hasDerivAt x hr0).neg.cexp
  apply (he.smul hCore).congr_deriv
  let a := Complex.exp (-infinityTheta x r)
  let phi := rayPhaseDerivative x r
  let H := actualGF k x (r : ℂ)
  let HD := actualGFDerivative k x (r : ℂ)
  let z := actualRayColumn k x r
  let D := rayNegativeDiagonal x r
  let E := infinityR5 k x (r : ℂ)
  have hn : actualLaxA k (r : ℂ) x * H = HD + H * (phi • sigma3 + E) :=
    actualGF_normal_form hslit (ray_F5_det_ne_zero hr.le)
  have ht : actualLaxA k (r : ℂ) x *ᵥ (a • (H *ᵥ z)) =
      a • (HD *ᵥ z + H *ᵥ ((phi • sigma3 + E) *ᵥ z)) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hn, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec]
  change a • (HD *ᵥ z + H *ᵥ (D *ᵥ z + E *ᵥ z)) + (a * -phi) • (H *ᵥ z) =
    actualLaxA k (r : ℂ) x *ᵥ (a • (H *ᵥ z))
  rw [ht, show D = phi • (1 : Mat2) + phi • sigma3 from rayNegativeDiagonal_split x r]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul]
  module

end WP.Analysis.PainleveRayColumnActual
