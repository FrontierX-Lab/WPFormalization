import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualVerticalGaugedMatrix

/-! Entire same-A matrix matched on the WHOLE actual inverse-phase domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma verticalHolomorphicDomain_convex (k : ℤ) (x : ℂ) :
    Convex ℝ (verticalHolomorphicDomain k x) :=
  (convex_Ioi (verticalRadius k x)).linear_preimage Complex.imLm

def verticalMatrixBasePoint (k : ℤ) (x : ℂ) : VerticalDomain k x :=
  ⟨((verticalRadius k x + 1 : ℝ) : ℂ) * I, by simp⟩

def actualPhaseCoefficient (k : ℤ) (x w : ℂ) : Mat2 :=
  actualSpectralAdj k x (actualPhaseInverse x w) * actualPhaseMatrix k x w

def actualVerticalCoefficient (k : ℤ) (x : ℂ) : Mat2 :=
  actualPhaseCoefficient k x (verticalMatrixBasePoint k x)

lemma actualPhaseCoefficient_hasDerivAt_zero (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    HasDerivAt (actualPhaseCoefficient k x) 0 (w : ℂ) := by
  have hAdj := (actualSpectralAdj_hasDerivAt k x (actualPhaseInverse x w)).scomp
    (w : ℂ) (verticalPhase_hasDerivAt w)
  have hY := actualPhaseMatrix_hasDerivAt k x w
  apply (mat2_hasDerivAt_mul hAdj hY).congr_deriv
  simp only [Function.comp_def, smul_mul_assoc, mul_smul_comm, neg_mul, mul_assoc,
    smul_neg, neg_add_cancel]

/-- True open convex-domain constancy, with the actual supplied point i(R+1). -/
lemma actualPhaseCoefficient_constant (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    actualPhaseCoefficient k x w = actualVerticalCoefficient k x := by
  have hd : DifferentiableOn ℂ (actualPhaseCoefficient k x) (verticalHolomorphicDomain k x) := by
    intro v hv
    have h := actualPhaseCoefficient_hasDerivAt_zero k x ⟨v, hv⟩
    exact h.differentiableAt.differentiableWithinAt
  have hz : (verticalHolomorphicDomain k x).EqOn (deriv (actualPhaseCoefficient k x)) 0 :=
    fun v hv => (actualPhaseCoefficient_hasDerivAt_zero k x ⟨v, hv⟩).deriv
  exact (verticalHolomorphicDomain_isOpen k x).is_const_of_deriv_eq_zero
    (verticalHolomorphicDomain_convex k x).isPreconnected hd hz
    w.property (verticalMatrixBasePoint k x).property

def actualEntireMatrix (k : ℤ) (x lam : ℂ) : Mat2 :=
  actualSpectralPsi k x lam * actualVerticalCoefficient k x

lemma actualEntireMatrix_hasDerivAt (k : ℤ) (x lam : ℂ) :
    HasDerivAt (actualEntireMatrix k x)
      (actualLaxA k lam x * actualEntireMatrix k x lam) lam := by
  convert! mat2_hasDerivAt_mul (actualSpectralPsi_hasDerivAt k x lam)
    (hasDerivAt_const lam (actualVerticalCoefficient k x)) using 1
  simp only [actualEntireMatrix, mul_zero, add_zero, mul_assoc]

lemma actualEntireMatrix_entire (k : ℤ) (x : ℂ) :
    AnalyticOnNhd ℂ (actualEntireMatrix k x) univ := by
  have hd : Differentiable ℂ (actualEntireMatrix k x) :=
    fun lam => (actualEntireMatrix_hasDerivAt k x lam).differentiableAt
  exact hd.differentiableOn.analyticOnNhd isOpen_univ

lemma actualEntireMatrix_zero (k : ℤ) (x : ℂ) :
    actualEntireMatrix k x 0 = actualVerticalCoefficient k x := by
  simp only [actualEntireMatrix, actualSpectralPsi_zero, one_mul]

/-- Matching holds at EVERY w in Omega, not merely the base point. -/
theorem actualEntireMatrix_matches (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    actualEntireMatrix k x (actualPhaseInverse x w) = actualPhaseMatrix k x w := by
  have hc := actualPhaseCoefficient_constant k x w
  have hm := congrArg (fun M : Mat2 => actualSpectralPsi k x (actualPhaseInverse x w) * M) hc
  rw [actualPhaseCoefficient, ← mul_assoc, actualSpectralPsi_mul_adj, one_mul] at hm
  exact hm.symm

lemma actualEntireMatrix_det_factor (k : ℤ) (x lam : ℂ) :
    Matrix.det (actualEntireMatrix k x lam) = Matrix.det (actualVerticalCoefficient k x) := by
  simp only [actualEntireMatrix, Matrix.det_mul, actualSpectralPsi_det_one, one_mul]

lemma actualPhaseMatrix_det (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    Matrix.det (actualPhaseMatrix k x w) =
      -Matrix.det (infinityF5 k x (actualPhaseInverse x w)) *
        Matrix.det (actualVerticalMatrix k x w) := by
  simp only [actualPhaseMatrix, actualGF, Matrix.det_mul, verticalAmbient_apply,
    branchGauge_det (slitPlane_ne_zero (verticalPhase_slit w)), phaseDiagonal_det]
  ring

lemma actualVerticalCoefficient_det_formula (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    Matrix.det (actualVerticalCoefficient k x) =
      -Matrix.det (infinityF5 k x (actualPhaseInverse x w)) *
        Matrix.det (actualVerticalMatrix k x w) := by
  rw [← actualEntireMatrix_det_factor k x (actualPhaseInverse x w),
    actualEntireMatrix_matches k x w, actualPhaseMatrix_det]

lemma actualVerticalCoefficient_det_ne_zero (k : ℤ) (x : ℂ) :
    Matrix.det (actualVerticalCoefficient k x) ≠ 0 := by
  rw [actualVerticalCoefficient_det_formula k x (verticalMatrixBasePoint k x)]
  exact mul_ne_zero (neg_ne_zero.mpr (verticalPhase_F5_det_ne_zero _))
    (actualVerticalMatrix_det_ne_zero k x _)

end WP.Analysis.PainleveVerticalActual
