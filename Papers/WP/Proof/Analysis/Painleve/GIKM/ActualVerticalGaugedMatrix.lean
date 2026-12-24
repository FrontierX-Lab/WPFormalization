import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualVerticalMatrixEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualRaySpectralEquation

/-! The SAME full matrix Volterra fixed point genuinely yields the pulled actual-A equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

def phaseDiagonal (w : ℂ) : Mat2 := !![Complex.exp w, 0; 0, Complex.exp (-w)]

lemma phaseDiagonal_det (w : ℂ) : Matrix.det (phaseDiagonal w) = 1 := by
  simp [phaseDiagonal, Matrix.det_fin_two, Complex.exp_neg]

lemma phaseDiagonal_inverse (w : ℂ) :
    phaseDiagonal w * phaseDiagonal (-w) = 1 ∧
      phaseDiagonal (-w) * phaseDiagonal w = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_neg]

lemma phaseDiagonal_hasDerivAt (w : ℂ) :
    HasDerivAt phaseDiagonal (sigma3 * phaseDiagonal w) w := by
  have hp : HasDerivAt Complex.exp (Complex.exp w) w := by
    simpa using (hasDerivAt_id w).cexp
  have hm : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-Complex.exp (-w)) w := by
    simpa using (hasDerivAt_id w).neg.cexp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [phaseDiagonal, sigma3, Matrix.mul_apply, Fin.sum_univ_two] using hp
  · simpa [phaseDiagonal, sigma3, Matrix.mul_apply, Fin.sum_univ_two] using
      hasDerivAt_const w (0 : ℂ)
  · simpa [phaseDiagonal, sigma3, Matrix.mul_apply, Fin.sum_univ_two] using
      hasDerivAt_const w (0 : ℂ)
  · simpa [phaseDiagonal, sigma3, Matrix.mul_apply, Fin.sum_univ_two] using hm

lemma verticalPhase_slit {k : ℤ} {x : ℂ} (w : VerticalDomain k x) :
    actualPhaseInverse x w ∈ slitPlane :=
  actualPhaseInverse_maps_slit (Or.inr (vertical_domain_im w).ne')
    (phaseInverse_annular_ready (vertical_domain_size w)).1

lemma verticalPhase_theta {k : ℤ} {x : ℂ} (w : VerticalDomain k x) :
    infinityTheta x (actualPhaseInverse x w) = w :=
  actualPhaseInverse_identity_slit (Or.inr (vertical_domain_im w).ne')
    (phaseInverse_annular_ready (vertical_domain_size w)).1

lemma verticalPhase_hasDerivAt {k : ℤ} {x : ℂ} (w : VerticalDomain k x) :
    HasDerivAt (actualPhaseInverse x) (deriv (actualPhaseInverse x) w) (w : ℂ) :=
  (actualPhaseInverse_analytic_slit (Or.inr (vertical_domain_im w).ne')
    (phaseInverse_annular_ready (vertical_domain_size w)).1).differentiableAt.hasDerivAt

lemma verticalPhase_deriv_mul {k : ℤ} {x : ℂ} (w : VerticalDomain k x) :
    deriv (actualPhaseInverse x) w *
      (2 * branchRoot (actualPhaseInverse x w) ^ 3 +
        x / (2 * branchRoot (actualPhaseInverse x w))) = 1 := by
  have hr := phaseInverse_annular_ready (vertical_domain_size w)
  have hs : (w : ℂ) ∈ slitPlane := Or.inr (vertical_domain_im w).ne'
  have hlow := phaseTheta_derivative_lower_slit hs hr.1 hr.2.2.2
  have hp : 2 * branchRoot (actualPhaseInverse x w) ^ 3 +
      x / (2 * branchRoot (actualPhaseInverse x w)) ≠ 0 :=
    norm_pos_iff.mp ((pow_pos (zero_lt_one.trans hr.2.2.1) 3).trans_le hlow)
  rw [(actualPhaseInverse_hasDerivAt_slit hs hr.1).deriv, inv_mul_cancel₀ hp]

lemma verticalPhase_F5_det_ne_zero {k : ℤ} {x : ℂ} (w : VerticalDomain k x) :
    Matrix.det (infinityF5 k x (actualPhaseInverse x w)) ≠ 0 := by
  have hi := (infinityF5_inverse_tail
    (phaseInverse_annular_ready (vertical_domain_size w)).2.1).1
  have hd := congrArg Matrix.det hi
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact zero_ne_one hd

/-- Pure matrix algebra for the actual scalar inverse chain rule and FULL commutator. -/
lemma mat2_gauge_commutator_identity {a p : ℂ} {A H HD S Z E T : Mat2}
    (ha : a * p = 1) (hn : A * H = HD + H * (p • S + E)) :
    ((a • HD) * Z + H * (S * Z - Z * S + (a • E) * Z)) * T +
      (H * Z) * (S * T) = a • (A * (H * Z * T)) := by
  have hnormal : a • (A * H) = a • HD + H * S + H * (a • E) := by
    calc
      _ = a • HD + a • (H * (p • S)) + a • (H * E) := by
        rw [hn, mul_add, smul_add, smul_add]
        abel
      _ = _ := by rw [mul_smul_comm, smul_smul, ha, one_smul, mul_smul_comm]
  calc
    _ = (a • HD + H * S + H * (a • E)) * Z * T := by noncomm_ring
    _ = (a • (A * H)) * Z * T := by rw [hnormal]
    _ = _ := by simp only [smul_mul_assoc, mul_assoc]

/-- Literal G(lambda) F5(lambda) W(w) exp(w sigma3), using the SAME original W. -/
def actualPhaseMatrix (k : ℤ) (x w : ℂ) : Mat2 :=
  actualGF k x (actualPhaseInverse x w) *
    verticalAmbient k x (actualVerticalMatrix k x) w * phaseDiagonal w

/-- Genuine pulled same-actual-A equation at EVERY point of the actual upper half-plane. -/
theorem actualPhaseMatrix_hasDerivAt (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    HasDerivAt (actualPhaseMatrix k x)
      (deriv (actualPhaseInverse x) w •
        (actualLaxA k (actualPhaseInverse x w) x * actualPhaseMatrix k x w)) (w : ℂ) := by
  have hlam := verticalPhase_hasDerivAt w
  have hH := (actualGF_hasDerivAt k x (verticalPhase_slit w)).scomp (w : ℂ) hlam
  have hW := actualVerticalMatrix_hasDerivAt k x w
  have hprod := mat2_hasDerivAt_mul (mat2_hasDerivAt_mul hH hW)
    (phaseDiagonal_hasDerivAt (w : ℂ))
  apply hprod.congr_deriv
  have hidentity := mat2_gauge_commutator_identity
    (A := actualLaxA k (actualPhaseInverse x w) x)
    (H := actualGF k x (actualPhaseInverse x w))
    (HD := actualGFDerivative k x (actualPhaseInverse x w))
    (S := sigma3) (Z := actualVerticalMatrix k x w)
    (E := infinityR5 k x (actualPhaseInverse x w)) (T := phaseDiagonal w)
    (verticalPhase_deriv_mul w)
    (actualGF_normal_form (verticalPhase_slit w) (verticalPhase_F5_det_ne_zero w))
  simpa only [Function.comp_def, actualPhaseMatrix, pulledPhaseResidual,
    verticalAmbient_apply] using hidentity

end WP.Analysis.PainleveVerticalActual
