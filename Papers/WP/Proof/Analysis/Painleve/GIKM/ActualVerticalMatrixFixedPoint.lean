import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualVerticalMatrixOperator

/-! The actual complete-space FULL matrix fixed point, true infinity limit and near-I inverse. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma verticalGreenIntegral_half_bound {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (w : VerticalDomain k x) : ‖verticalGreenIntegral k x z w‖ ≤ ‖z‖ / 2 := by
  have hR := (verticalRadius_bounds k x).1
  have hw : verticalRadius k x ≤ ‖(w : ℂ)‖ :=
    w.property.le.trans ((le_abs_self _).trans (abs_im_le_norm _))
  have hp := Real.rpow_le_rpow_of_nonpos hR hw (by norm_num : (-1 / 5 : ℝ) ≤ 0)
  have hC : 0 ≤ 12 * phaseResidualBound k x :=
    mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x)
  have hc : 12 * phaseResidualBound k x * verticalRadius k x ^ (-1 / 5 : ℝ) ≤ 1 / 2 := by
    have hB := verticalRadius_budget k x
    nlinarith
  calc
    _ ≤ 12 * phaseResidualBound k x * ‖z‖ * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) :=
      verticalGreenIntegral_norm z w
    _ ≤ 12 * phaseResidualBound k x * ‖z‖ * verticalRadius k x ^ (-1 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hC (norm_nonneg z))
    _ = (12 * phaseResidualBound k x * verticalRadius k x ^ (-1 / 5 : ℝ)) * ‖z‖ := by ring
    _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul, mul_comm (‖z‖)] using
      mul_le_mul_of_nonneg_right hc (norm_nonneg z)

lemma verticalVolterraValue_norm {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (w : VerticalDomain k x) : ‖verticalVolterraValue k x z w‖ ≤ 1 + ‖z‖ / 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_one, norm_smul, Complex.norm_I, one_mul]
  exact add_le_add le_rfl (verticalGreenIntegral_half_bound z w)

def verticalVolterraOperator (k : ℤ) (x : ℂ) (z : VerticalSpace k x) : VerticalSpace k x :=
  BoundedContinuousFunction.ofNormedAddCommGroup (verticalVolterraValue k x z)
    (verticalVolterraValue_continuous k x z) (1 + ‖z‖ / 2) (verticalVolterraValue_norm z)

lemma verticalVolterraOperator_norm (k : ℤ) (x : ℂ) (z : VerticalSpace k x) :
    ‖verticalVolterraOperator k x z‖ ≤ 1 + ‖z‖ / 2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  exact verticalVolterraValue_norm z

lemma verticalVolterraOperator_sub_norm (k : ℤ) (x : ℂ) (z y : VerticalSpace k x) :
    ‖verticalVolterraOperator k x z - verticalVolterraOperator k x y‖ ≤ ‖z - y‖ / 2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro w
  change ‖verticalVolterraValue k x z w - verticalVolterraValue k x y w‖ ≤ _
  rw [verticalVolterraValue_sub, norm_neg, norm_smul, Complex.norm_I, one_mul]
  exact verticalGreenIntegral_half_bound (z - y) w

/-- Real Banach contraction on the ACTUAL complete BCF space of FULL matrices. -/
theorem verticalVolterraOperator_contracting (k : ℤ) (x : ℂ) :
    ContractingWith (1 / 2 : ℝ≥0) (verticalVolterraOperator k x) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro z y
  simpa [dist_eq_norm, div_eq_mul_inv, mul_comm] using verticalVolterraOperator_sub_norm k x z y

def actualVerticalMatrix (k : ℤ) (x : ℂ) : VerticalSpace k x :=
  ContractingWith.fixedPoint (verticalVolterraOperator k x)
    (verticalVolterraOperator_contracting k x)

lemma actualVerticalMatrix_isFixedPt (k : ℤ) (x : ℂ) :
    verticalVolterraOperator k x (actualVerticalMatrix k x) = actualVerticalMatrix k x :=
  (verticalVolterraOperator_contracting k x).fixedPoint_isFixedPt

lemma actualVerticalMatrix_norm (k : ℤ) (x : ℂ) : ‖actualVerticalMatrix k x‖ ≤ 2 := by
  have h := verticalVolterraOperator_norm k x (actualVerticalMatrix k x)
  rw [actualVerticalMatrix_isFixedPt] at h
  linarith

lemma actualVerticalMatrix_equation (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    actualVerticalMatrix k x w = 1 - I •
      (∫ s : ℝ in Ioi 0, verticalLeft s *
        (pulledPhaseResidual k x (verticalShift k x w s) *
          actualVerticalMatrix k x (verticalShift k x w s)) * verticalRight s) := by
  have he := congrArg (fun z : VerticalSpace k x => z w) (actualVerticalMatrix_isFixedPt k x)
  exact he.symm

lemma actualVerticalMatrix_tail_bound (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    ‖actualVerticalMatrix k x w - 1‖ ≤ 24 * phaseResidualBound k x *
      ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
  rw [actualVerticalMatrix_equation]
  have he (M : Mat2) : 1 - I • M - 1 = -(I • M) := by abel
  rw [he, norm_neg, norm_smul, Complex.norm_I, one_mul]
  apply (verticalGreenIntegral_norm (actualVerticalMatrix k x) w).trans
  have hC : 0 ≤ 12 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have h := mul_le_mul_of_nonneg_left (actualVerticalMatrix_norm k x) hC
  convert! h using 1 <;> ring

lemma actualVerticalMatrix_near_one (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    ‖actualVerticalMatrix k x w - 1‖ ≤ 1 / 8 := by
  apply (actualVerticalMatrix_tail_bound k x w).trans
  apply le_trans _ (verticalRadius_budget k x)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (verticalRadius_bounds k x).1
      (w.property.le.trans ((le_abs_self _).trans (abs_im_le_norm _))) (by norm_num))
    (mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x))

lemma actualVerticalMatrix_det_ne_zero (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    Matrix.det (actualVerticalMatrix k x w) ≠ 0 := by
  have h := mat2_det_close_one (actualVerticalMatrix_near_one k x w)
  intro hz
  norm_num [hz] at h

def actualVerticalMatrixInverse (k : ℤ) (x : ℂ) (w : VerticalDomain k x) : Mat2 :=
  (Matrix.det (actualVerticalMatrix k x w))⁻¹ • Matrix.adjugate (actualVerticalMatrix k x w)

lemma actualVerticalMatrix_inverse (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    actualVerticalMatrixInverse k x w * actualVerticalMatrix k x w = 1 ∧
      actualVerticalMatrix k x w * actualVerticalMatrixInverse k x w = 1 := by
  have hd := actualVerticalMatrix_det_ne_zero k x w
  constructor
  · simp only [actualVerticalMatrixInverse, smul_mul_assoc, Matrix.adjugate_mul, smul_smul]
    rw [inv_mul_cancel₀ hd, one_smul]
  · simp only [actualVerticalMatrixInverse, mul_smul_comm, Matrix.mul_adjugate, smul_smul]
    rw [inv_mul_cancel₀ hd, one_smul]

lemma vertical_norm_unbounded (k : ℤ) (x : ℂ) (A : ℝ) :
    ∃ w : VerticalDomain k x, A < ‖(w : ℂ)‖ := by
  let r : ℝ := verticalRadius k x + |A| + 1
  have hr : verticalRadius k x < r := by dsimp [r]; linarith [abs_nonneg A]
  let w : VerticalDomain k x := ⟨(r : ℂ) * I, by simpa using hr⟩
  refine ⟨w, ?_⟩
  change A < ‖(r : ℂ) * I‖
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ((verticalRadius_bounds k x).1.trans hr)]
  dsimp [r]
  linarith [le_abs_self A, (verticalRadius_bounds k x).1]

lemma vertical_norm_filter_neBot (k : ℤ) (x : ℂ) :
    NeBot (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) := by
  apply comap_neBot
  intro s hs
  obtain ⟨A, hA⟩ := mem_atTop_sets.mp hs
  obtain ⟨w, hw⟩ := vertical_norm_unbounded k x A
  exact ⟨w, hA _ hw.le⟩

/-- WHOLE matrix normalization at complex infinity in the actual upper half-plane. -/
theorem actualVerticalMatrix_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun w : VerticalDomain k x => actualVerticalMatrix k x w)
      (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 (1 : Mat2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun w : VerticalDomain k x => ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ))
      (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 0) := by
    have hn : Tendsto (fun w : VerticalDomain k x => ‖(w : ℂ)‖)
        (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) atTop := tendsto_comap
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hn
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa only [mul_zero] using ht.const_mul (24 * phaseResidualBound k x))
  exact Eventually.of_forall (actualVerticalMatrix_tail_bound k x)

/-- Genuine actual FULL matrix fixedpoint/infinity limit/inverse, with NO ODE or sector field. -/
theorem exists_actual_vertical_matrix_volterra (k : ℤ) {x : ℂ}
    (_hx : x ∈ actualKapaevRegularSet k) :
    ∃ W : VerticalSpace k x, ‖W‖ ≤ 2 ∧
      (∀ w : VerticalDomain k x, W w = 1 - I •
        (∫ s : ℝ in Ioi 0, verticalLeft s *
          (pulledPhaseResidual k x (verticalShift k x w s) * W (verticalShift k x w s)) *
            verticalRight s)) ∧
      (∀ w : VerticalDomain k x, ‖W w - 1‖ ≤ 24 * phaseResidualBound k x *
        ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) ∧ ‖W w - 1‖ ≤ 1 / 8) ∧
      (∃ V : VerticalDomain k x → Mat2, ∀ w, V w * W w = 1 ∧ W w * V w = 1) ∧
      Tendsto (fun w : VerticalDomain k x => W w)
        (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 (1 : Mat2)) := by
  exact ⟨actualVerticalMatrix k x, actualVerticalMatrix_norm k x, actualVerticalMatrix_equation k x,
    fun w => ⟨actualVerticalMatrix_tail_bound k x w, actualVerticalMatrix_near_one k x w⟩,
    ⟨actualVerticalMatrixInverse k x, actualVerticalMatrix_inverse k x⟩,
    actualVerticalMatrix_tendsto k x⟩

end WP.Analysis.PainleveVerticalActual
