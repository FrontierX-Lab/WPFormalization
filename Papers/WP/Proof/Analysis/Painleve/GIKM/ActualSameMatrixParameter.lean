import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualParameterCommonTail

/-! Literal common Picard iterates identify parameter limits with the SAME old W. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

def parameterMatrixIterate (k : ℤ) : ℕ → ℂ → ℂ → Mat2 :=
  Nat.rec (motive := fun _ => ℂ → ℂ → Mat2) (fun _ _ => 1)
    (fun _ prev x w => 1 - I • ∫ s : ℝ in Ioi 0, verticalConjugate s
      (pulledPhaseResidual k x (w + (max 0 s : ℝ) * I) *
        prev x (w + (max 0 s : ℝ) * I)))

lemma actualVerticalIterate_succ (k : ℤ) (x : ℂ) (n : ℕ) :
    actualVerticalIterate k x (n + 1) =
      verticalVolterraOperator k x (actualVerticalIterate k x n) := by
  simp only [actualVerticalIterate, Function.iterate_succ_apply']

lemma parameterMatrixIterate_matches (k : ℤ) (x : ℂ) (n : ℕ) (w : VerticalDomain k x) :
    parameterMatrixIterate k n x w = actualVerticalIterate k x n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
      rw [actualVerticalIterate_succ]
      change 1 - I • (∫ s : ℝ in Ioi 0, _) =
        verticalVolterraValue k x (actualVerticalIterate k x n) w
      unfold verticalVolterraValue verticalGreenIntegral verticalGreenTerm
      congr 2
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      change verticalConjugate s
        (pulledPhaseResidual k x (verticalShift k x w s) *
          parameterMatrixIterate k n x (verticalShift k x w s)) = _
      rw [ih]

lemma actualVerticalIterate_norm_le_two (k : ℤ) (x : ℂ) (n : ℕ) :
    ‖actualVerticalIterate k x n‖ ≤ 2 := by
  induction n with
  | zero =>
      apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
      intro w
      change ‖(1 : Mat2)‖ ≤ 2
      norm_num
  | succ n ih =>
      rw [actualVerticalIterate_succ]
      exact (verticalVolterraOperator_norm k x _).trans (by linarith)

lemma parameterMatrixIterate_error (k : ℤ) (x : ℂ) (n : ℕ) (w : VerticalDomain k x) :
    ‖parameterMatrixIterate k n x w - actualVerticalMatrix k x w‖ ≤
      6 * (1 / 2 : ℝ) ^ n := by
  rw [parameterMatrixIterate_matches]
  have hc : ‖BoundedContinuousFunction.const (VerticalDomain k x) (1 : Mat2)‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro v
    exact norm_one.le
  have hd : dist (BoundedContinuousFunction.const (VerticalDomain k x) (1 : Mat2))
      (verticalVolterraOperator k x (BoundedContinuousFunction.const _ (1 : Mat2))) ≤ 3 := by
    rw [dist_eq_norm]
    apply (norm_sub_le _ _).trans
    have hh := verticalVolterraOperator_norm k x
      (BoundedContinuousFunction.const (VerticalDomain k x) (1 : Mat2))
    linarith
  have he := (verticalVolterraOperator_contracting k x).apriori_dist_iterate_fixedPoint_le
    (BoundedContinuousFunction.const _ (1 : Mat2)) n
  have he' : dist (actualVerticalIterate k x n) (actualVerticalMatrix k x) ≤
      6 * (1 / 2 : ℝ) ^ n := by
    apply he.trans
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at *
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have heval : ‖actualVerticalIterate k x n w - actualVerticalMatrix k x w‖ ≤
      dist (actualVerticalIterate k x n) (actualVerticalMatrix k x) := by
    simpa only [dist_eq_norm] using
      (BoundedContinuousFunction.dist_coe_le_dist (f := actualVerticalIterate k x n)
        (g := actualVerticalMatrix k x) w)
  exact heval.trans he'

def parameterMatrixKernel (k : ℤ) (n : ℕ) (x w : ℂ) (s : ℝ) : Mat2 :=
  verticalConjugate s (pulledPhaseResidual k x (w + (max 0 s : ℝ) * I) *
    parameterMatrixIterate k n x (w + (max 0 s : ℝ) * I))

lemma parameterMatrixKernel_matches (k : ℤ) (x : ℂ) (n : ℕ) (w : VerticalDomain k x)
    (s : ℝ) : parameterMatrixKernel k n x w s =
      verticalGreenTerm k x (actualVerticalIterate k x n) w s := by
  change verticalConjugate s (pulledPhaseResidual k x (verticalShift k x w s) *
    parameterMatrixIterate k n x (verticalShift k x w s)) = _
  rw [parameterMatrixIterate_matches]
  rfl

lemma parameterMatrixKernel_measurable {k : ℤ} {x w : ℂ} (n : ℕ)
    (hw : verticalRadius k x < w.im) :
    AEStronglyMeasurable (parameterMatrixKernel k n x w) (volume.restrict (Ioi 0)) := by
  have he : parameterMatrixKernel k n x w =
      verticalGreenTerm k x (actualVerticalIterate k x n) ⟨w, hw⟩ :=
    funext (parameterMatrixKernel_matches k x n ⟨w, hw⟩)
  rw [he]
  exact ((verticalGreenTerm_continuous k x _).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable

lemma parameterMatrixKernel_uniform_bound {k : ℤ} {x w : ℂ} {R L : ℝ}
    (n : ℕ) (hR : 0 < R) (hRad : verticalRadius k x < R)
    (hL : phaseResidualBound k x ≤ L) (hw : R < w.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖parameterMatrixKernel k n x w s‖ ≤ 4 * L * (s + R) ^ (-6 / 5 : ℝ) := by
  let v : VerticalDomain k x := ⟨w, hRad.trans hw⟩
  rw [show w = (v : ℂ) from rfl, parameterMatrixKernel_matches]
  apply (verticalGreenTerm_norm (actualVerticalIterate k x n) v hs).trans
  have hn : s + R ≤ ‖w + (s : ℂ) * I‖ := by
    have hh := (vertical_norm_lower (vertical_domain_im v).le hs).2.2
    linarith
  have hp := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < s + R) hn
    (by norm_num : (-6 / 5 : ℝ) ≤ 0)
  have hLN : 0 ≤ L := (phaseResidualBound_nonneg k x).trans hL
  calc
    _ ≤ 2 * L * 2 * (s + R) ^ (-6 / 5 : ℝ) := by
      gcongr
      exact actualVerticalIterate_norm_le_two k x n
    _ = _ := by ring

lemma parameterMatrixIterate_parameter_holomorphic {k : ℤ} {U : Set ℂ} {R L : ℝ}
    (hU : IsOpen U) (hR : 0 < R)
    (hReg : U ⊆ actualKapaevRegularSet k)
    (hRad : ∀ x ∈ U, verticalRadius k x < R)
    (hL : ∀ x ∈ U, phaseResidualBound k x ≤ L)
    (n : ℕ) (w : ℂ) (hw : R < w.im) :
    DifferentiableOn ℂ (fun x => parameterMatrixIterate k n x w) U := by
  classical
  induction n generalizing w with
  | zero => exact differentiableOn_const _
  | succ n ih =>
      let F : ℂ → ℝ → Mat2 := fun x s => if x ∈ U then parameterMatrixKernel k n x w s else 0
      have hmeas : ∀ x, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) := by
        intro x
        by_cases hx : x ∈ U
        · simpa only [F, hx, ite_true] using
            parameterMatrixKernel_measurable n ((hRad x hx).trans hw)
        · simpa only [F, hx, ite_false] using
            (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0 : Mat2))
              (volume.restrict (Ioi 0)))
      have hhol : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi 0)),
          DifferentiableOn ℂ (fun x => F x s) U := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs0 : 0 < s := hs
        let v : ℂ := w + (s : ℂ) * I
        have hv : R < v.im := by dsimp [v]; simp; linarith
        have hres : DifferentiableOn ℂ (fun x => pulledPhaseResidual k x v) U := by
          intro x hx
          exact (pulledPhaseResidual_parameter_analytic (hReg hx)
            ((hRad x hx).trans hv)).differentiableAt.differentiableWithinAt
        have hprod := differentiableOn_mat2_mul
          (differentiableOn_mat2_mul (differentiableOn_const (c := verticalLeft s))
            (differentiableOn_mat2_mul hres (ih v hv)))
          (differentiableOn_const (c := verticalRight s))
        apply hprod.congr
        intro x hx
        simp only [F, hx, ite_true, parameterMatrixKernel, max_eq_right hs0.le,
          verticalConjugate, v]
      have hbound : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi 0)),
          ∀ x ∈ U, ‖F x s‖ ≤ 4 * L * (s + R) ^ (-6 / 5 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
        simpa only [F, hx, ite_true] using
          parameterMatrixKernel_uniform_bound n hR (hRad x hx) (hL x hx) hw hs.le
      have hint : Integrable (fun s : ℝ => 4 * L * (s + R) ^ (-6 / 5 : ℝ))
          (volume.restrict (Ioi 0)) :=
        (integrableOn_add_rpow_Ioi_of_lt (a := (-6 / 5 : ℝ)) (m := R)
          (by norm_num) (by linarith : -R < 0)).const_mul _
      have hInt := differentiableOn_integral_of_holomorphic_dominated hU hmeas hhol hbound hint
      apply ((differentiableOn_const (c := (1 : Mat2))).sub
        (hInt.fun_const_smul I)).congr
      intro x hx
      change parameterMatrixIterate k (n + 1) x w = 1 - I • ∫ s : ℝ in Ioi 0, F x s
      simp only [parameterMatrixIterate, F, hx, ite_true, parameterMatrixKernel]

lemma parameterMatrixIterate_parameter_uniform_limit {k : ℤ} {U : Set ℂ} {R : ℝ}
    (hRad : ∀ x ∈ U, verticalRadius k x < R) (w : ℂ) (hw : R < w.im) :
    TendstoUniformlyOn (fun n x => parameterMatrixIterate k n x w)
      (fun x => verticalAmbient k x (actualVerticalMatrix k x) w) atTop U := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 6 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 6
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
  let v : VerticalDomain k x := ⟨w, (hRad x hx).trans hw⟩
  change dist (verticalAmbient k x (actualVerticalMatrix k x) (v : ℂ))
    (parameterMatrixIterate k n x (v : ℂ)) < ε
  rw [verticalAmbient_apply, dist_comm, dist_eq_norm]
  exact (parameterMatrixIterate_error k x n v).trans_lt hn

/-- The original W is analytic in x near EVERY point of its original x₀-dependent Omega. -/
theorem actualVerticalMatrix_parameter_analytic {k : ℤ} {x₀ w : ℂ}
    (hx : x₀ ∈ actualKapaevRegularSet k) (hw : verticalRadius k x₀ < w.im) :
    AnalyticAt ℂ (fun x => verticalAmbient k x (actualVerticalMatrix k x) w) x₀ := by
  let R : ℝ := (verticalRadius k x₀ + w.im) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith [(verticalRadius_bounds k x₀).1]
  have hR : verticalRadius k x₀ < R := by dsimp [R]; linarith
  have hwR : R < w.im := by dsimp [R]; linarith
  obtain ⟨r, L, hr, _hL0, hReg, hTail⟩ := exists_common_parameter_tail hx hR
  have hRad : ∀ x ∈ ball x₀ (2 * r), verticalRadius k x < R :=
    fun x hx => (hTail x (ball_subset_closedBall hx)).1
  have hd := (parameterMatrixIterate_parameter_uniform_limit hRad w hwR).tendstoLocallyUniformlyOn
    |>.differentiableOn
      (Eventually.of_forall (fun n => parameterMatrixIterate_parameter_holomorphic
        isOpen_ball hR0 (ball_subset_closedBall.trans hReg) hRad
        (fun x hx => (hTail x (ball_subset_closedBall hx)).2) n w hwR)) isOpen_ball
  exact hd.analyticOnNhd isOpen_ball x₀ (mem_ball_self (by positivity))

end WP.Analysis.PainleveVerticalActual

