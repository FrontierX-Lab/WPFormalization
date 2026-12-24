import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualLowerCommonColumnConnection

/-! Parameter analyticity of the SAME original lower fixed point and entire frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveLowerActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayActual
open PainleveRayColumnActual PainleveVerticalActual PainleveCommonColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma lowerResidual_parameter_analytic {k : ℤ} {x w : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (hw : verticalRadius k x < -w.im) :
    AnalyticAt ℂ (fun z => pulledPhaseResidual k z w) x := by
  let v : LowerDomain k x := ⟨w, hw⟩
  have hs : w ∈ slitPlane := Or.inr (by have := lower_domain_im v; linarith)
  have hr := phaseInverse_annular_ready (lower_domain_size v)
  have hl := phaseInverse_parameter_analytic hr.1
  have hsl := lowerPhase_slit v
  have ht := branchRoot_path_analytic hl hsl
  have ht0 := branchRoot_ne_zero (slitPlane_ne_zero hsl)
  have hp0 : 2 * branchRoot (actualPhaseInverse x w) ^ 3 +
      x / (2 * branchRoot (actualPhaseInverse x w)) ≠ 0 := by
    have hh := phaseTheta_derivative_lower_slit hs hr.1 hr.2.2.2
    exact norm_pos_iff.mp ((pow_pos (zero_lt_one.trans hr.2.2.1) 3).trans_le hh)
  have hp : AnalyticAt ℂ (fun z =>
      (2 * branchRoot (actualPhaseInverse z w) ^ 3 +
        z / (2 * branchRoot (actualPhaseInverse z w)))⁻¹) x :=
    ((analyticAt_const.mul (ht.pow 3)).add
      (analyticAt_id.div (analyticAt_const.mul ht) (mul_ne_zero (by norm_num) ht0))).inv hp0
  have hres := analyticAt_mat2_mul
    (infinityF5Inv_path_analytic hx hl hsl (lowerPhase_F5_det_ne_zero v))
    (infinityE5_path_analytic hx hl hsl)
  apply (hp.smul hres).congr
  have hnear := (verticalRadius_continuousAt hx).eventually_lt_const hw
  filter_upwards [hnear] with z hz
  have hrz := phaseInverse_annular_ready (lower_domain_size (⟨w, hz⟩ : LowerDomain k z))
  rw [pulledPhaseResidual, (actualPhaseInverse_hasDerivAt_slit hs hrz.1).deriv]
  rfl

def lowerParameterIterate (k : ℤ) : ℕ → ℂ → ℂ → Mat2 :=
  Nat.rec (motive := fun _ => ℂ → ℂ → Mat2) (fun _ _ => 1)
    (fun _ prev x w => 1 + I • ∫ s : ℝ in Ioi 0, verticalConjugate (-s)
      (pulledPhaseResidual k x (w - (max 0 s : ℝ) * I) *
        prev x (w - (max 0 s : ℝ) * I)))

lemma actualLowerIterate_succ (k : ℤ) (x : ℂ) (n : ℕ) :
    actualLowerIterate k x (n + 1) =
      lowerVolterraOperator k x (actualLowerIterate k x n) := by
  simp only [actualLowerIterate, Function.iterate_succ_apply']

lemma lowerParameterIterate_matches (k : ℤ) (x : ℂ) (n : ℕ) (w : LowerDomain k x) :
    lowerParameterIterate k n x w = actualLowerIterate k x n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
      rw [actualLowerIterate_succ]
      change 1 + I • (∫ s : ℝ in Ioi 0, _) =
        lowerVolterraValue k x (actualLowerIterate k x n) w
      unfold lowerVolterraValue lowerGreenIntegral lowerGreenTerm
      congr 2
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      change verticalConjugate (-s)
        (pulledPhaseResidual k x (lowerShift k x w s) *
          lowerParameterIterate k n x (lowerShift k x w s)) = _
      rw [ih]

lemma actualLowerIterate_norm_le_two (k : ℤ) (x : ℂ) (n : ℕ) :
    ‖actualLowerIterate k x n‖ ≤ 2 := by
  induction n with
  | zero =>
      apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
      intro w
      change ‖(1 : Mat2)‖ ≤ 2
      norm_num
  | succ n ih =>
      rw [actualLowerIterate_succ]
      exact (lowerVolterraOperator_norm k x _).trans (by linarith)

lemma lowerParameterIterate_error (k : ℤ) (x : ℂ) (n : ℕ) (w : LowerDomain k x) :
    ‖lowerParameterIterate k n x w - actualLowerMatrix k x w‖ ≤
      6 * (1 / 2 : ℝ) ^ n := by
  rw [lowerParameterIterate_matches]
  have hc : ‖BoundedContinuousFunction.const (LowerDomain k x) (1 : Mat2)‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro v
    exact norm_one.le
  have hd : dist (BoundedContinuousFunction.const (LowerDomain k x) (1 : Mat2))
      (lowerVolterraOperator k x (BoundedContinuousFunction.const _ (1 : Mat2))) ≤ 3 := by
    rw [dist_eq_norm]
    apply (norm_sub_le _ _).trans
    have hh := lowerVolterraOperator_norm k x
      (BoundedContinuousFunction.const (LowerDomain k x) (1 : Mat2))
    linarith
  have he := (lowerVolterraOperator_contracting k x).apriori_dist_iterate_fixedPoint_le
    (BoundedContinuousFunction.const _ (1 : Mat2)) n
  have he' : dist (actualLowerIterate k x n) (actualLowerMatrix k x) ≤
      6 * (1 / 2 : ℝ) ^ n := by
    apply he.trans
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at *
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have heval : ‖actualLowerIterate k x n w - actualLowerMatrix k x w‖ ≤
      dist (actualLowerIterate k x n) (actualLowerMatrix k x) := by
    simpa only [dist_eq_norm] using
      (BoundedContinuousFunction.dist_coe_le_dist (f := actualLowerIterate k x n)
        (g := actualLowerMatrix k x) w)
  exact heval.trans he'

def lowerParameterKernel (k : ℤ) (n : ℕ) (x w : ℂ) (s : ℝ) : Mat2 :=
  verticalConjugate (-s) (pulledPhaseResidual k x (w - (max 0 s : ℝ) * I) *
    lowerParameterIterate k n x (w - (max 0 s : ℝ) * I))

lemma lowerParameterKernel_matches (k : ℤ) (x : ℂ) (n : ℕ) (w : LowerDomain k x)
    (s : ℝ) : lowerParameterKernel k n x w s =
      lowerGreenTerm k x (actualLowerIterate k x n) w s := by
  change verticalConjugate (-s) (pulledPhaseResidual k x (lowerShift k x w s) *
    lowerParameterIterate k n x (lowerShift k x w s)) = _
  rw [lowerParameterIterate_matches]
  rfl

lemma lowerParameterKernel_measurable {k : ℤ} {x w : ℂ} (n : ℕ)
    (hw : verticalRadius k x < -w.im) :
    AEStronglyMeasurable (lowerParameterKernel k n x w) (volume.restrict (Ioi 0)) := by
  have he : lowerParameterKernel k n x w =
      lowerGreenTerm k x (actualLowerIterate k x n) ⟨w, hw⟩ :=
    funext (lowerParameterKernel_matches k x n ⟨w, hw⟩)
  rw [he]
  exact ((lowerGreenTerm_continuous k x _).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable

lemma lowerParameterKernel_uniform_bound {k : ℤ} {x w : ℂ} {R L : ℝ}
    (n : ℕ) (hR : 0 < R) (hRad : verticalRadius k x < R)
    (hL : phaseResidualBound k x ≤ L) (hw : R < -w.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖lowerParameterKernel k n x w s‖ ≤ 4 * L * (s + R) ^ (-6 / 5 : ℝ) := by
  let v : LowerDomain k x := ⟨w, hRad.trans hw⟩
  rw [show w = (v : ℂ) from rfl, lowerParameterKernel_matches]
  apply (lowerGreenTerm_norm (actualLowerIterate k x n) v hs).trans
  have hn : s + R ≤ ‖w - (s : ℂ) * I‖ := by
    have hh := (lower_norm_lower (lower_domain_im v).le hs).2.2
    linarith
  have hp := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < s + R) hn
    (by norm_num : (-6 / 5 : ℝ) ≤ 0)
  have hLN : 0 ≤ L := (phaseResidualBound_nonneg k x).trans hL
  calc
    _ ≤ 2 * L * 2 * (s + R) ^ (-6 / 5 : ℝ) := by
      gcongr
      exact actualLowerIterate_norm_le_two k x n
    _ = _ := by ring

lemma lowerParameterIterate_parameter_holomorphic {k : ℤ} {U : Set ℂ} {R L : ℝ}
    (hU : IsOpen U) (hR : 0 < R)
    (hReg : U ⊆ actualKapaevRegularSet k)
    (hRad : ∀ x ∈ U, verticalRadius k x < R)
    (hL : ∀ x ∈ U, phaseResidualBound k x ≤ L)
    (n : ℕ) (w : ℂ) (hw : R < -w.im) :
    DifferentiableOn ℂ (fun x => lowerParameterIterate k n x w) U := by
  classical
  induction n generalizing w with
  | zero => exact differentiableOn_const _
  | succ n ih =>
      let F : ℂ → ℝ → Mat2 := fun x s => if x ∈ U then lowerParameterKernel k n x w s else 0
      have hmeas : ∀ x, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) := by
        intro x
        by_cases hx : x ∈ U
        · simpa only [F, hx, ite_true] using
            lowerParameterKernel_measurable n ((hRad x hx).trans hw)
        · simpa only [F, hx, ite_false] using
            (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0 : Mat2))
              (volume.restrict (Ioi 0)))
      have hhol : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi 0)),
          DifferentiableOn ℂ (fun x => F x s) U := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs0 : 0 < s := hs
        let v : ℂ := w - (s : ℂ) * I
        have hv : R < -v.im := by dsimp [v]; simp; linarith
        have hres : DifferentiableOn ℂ (fun x => pulledPhaseResidual k x v) U := by
          intro x hx
          exact (lowerResidual_parameter_analytic (hReg hx)
            ((hRad x hx).trans hv)).differentiableAt.differentiableWithinAt
        have hprod := differentiableOn_mat2_mul
          (differentiableOn_mat2_mul (differentiableOn_const (c := verticalLeft (-s)))
            (differentiableOn_mat2_mul hres (ih v hv)))
          (differentiableOn_const (c := verticalRight (-s)))
        apply hprod.congr
        intro x hx
        simp only [F, hx, ite_true, lowerParameterKernel, max_eq_right hs0.le,
          verticalConjugate, v]
      have hbound : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi 0)),
          ∀ x ∈ U, ‖F x s‖ ≤ 4 * L * (s + R) ^ (-6 / 5 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
        simpa only [F, hx, ite_true] using
          lowerParameterKernel_uniform_bound n hR (hRad x hx) (hL x hx) hw hs.le
      have hint : Integrable (fun s : ℝ => 4 * L * (s + R) ^ (-6 / 5 : ℝ))
          (volume.restrict (Ioi 0)) :=
        (integrableOn_add_rpow_Ioi_of_lt (a := (-6 / 5 : ℝ)) (m := R)
          (by norm_num) (by linarith : -R < 0)).const_mul _
      have hInt := differentiableOn_integral_of_holomorphic_dominated hU hmeas hhol hbound hint
      apply ((differentiableOn_const (c := (1 : Mat2))).add
        (hInt.fun_const_smul I)).congr
      intro x hx
      change lowerParameterIterate k (n + 1) x w = 1 + I • ∫ s : ℝ in Ioi 0, F x s
      simp only [lowerParameterIterate, F, hx, ite_true, lowerParameterKernel]

lemma lowerParameterIterate_parameter_uniform_limit {k : ℤ} {U : Set ℂ} {R : ℝ}
    (hRad : ∀ x ∈ U, verticalRadius k x < R) (w : ℂ) (hw : R < -w.im) :
    TendstoUniformlyOn (fun n x => lowerParameterIterate k n x w)
      (fun x => lowerAmbient k x (actualLowerMatrix k x) w) atTop U := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 6 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 6
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
  let v : LowerDomain k x := ⟨w, (hRad x hx).trans hw⟩
  change dist (lowerAmbient k x (actualLowerMatrix k x) (v : ℂ))
    (lowerParameterIterate k n x (v : ℂ)) < ε
  rw [lowerAmbient_apply, dist_comm, dist_eq_norm]
  exact (lowerParameterIterate_error k x n v).trans_lt hn

/-- The original W is analytic in x near EVERY point of its original x₀-dependent Omega. -/
theorem actualLowerMatrix_parameter_analytic {k : ℤ} {x₀ w : ℂ}
    (hx : x₀ ∈ actualKapaevRegularSet k) (hw : verticalRadius k x₀ < -w.im) :
    AnalyticAt ℂ (fun x => lowerAmbient k x (actualLowerMatrix k x) w) x₀ := by
  let R : ℝ := (verticalRadius k x₀ + -w.im) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith [(verticalRadius_bounds k x₀).1]
  have hR : verticalRadius k x₀ < R := by dsimp [R]; linarith
  have hwR : R < -w.im := by dsimp [R]; linarith
  obtain ⟨r, L, hr, _hL0, hReg, hTail⟩ := exists_common_parameter_tail hx hR
  have hRad : ∀ x ∈ ball x₀ (2 * r), verticalRadius k x < R :=
    fun x hx => (hTail x (ball_subset_closedBall hx)).1
  have hd := (lowerParameterIterate_parameter_uniform_limit hRad w hwR).tendstoLocallyUniformlyOn
    |>.differentiableOn
      (Eventually.of_forall (fun n => lowerParameterIterate_parameter_holomorphic
        isOpen_ball hR0 (ball_subset_closedBall.trans hReg) hRad
        (fun x hx => (hTail x (ball_subset_closedBall hx)).2) n w hwR)) isOpen_ball
  exact hd.analyticOnNhd isOpen_ball x₀ (mem_ball_self (by positivity))

lemma actualLowerPhaseMatrix_parameter_analytic {k : ℤ} {x w : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (hw : verticalRadius k x < -w.im) :
    AnalyticAt ℂ (fun z => actualLowerPhaseMatrix k z w) x := by
  let v : LowerDomain k x := ⟨w, hw⟩
  have hPhase := phaseInverse_parameter_analytic
    (phaseInverse_annular_ready (lower_domain_size v)).1
  exact analyticAt_mat2_mul
    (analyticAt_mat2_mul (actualGF_path_analytic hx hPhase (lowerPhase_slit v))
      (actualLowerMatrix_parameter_analytic hx hw)) analyticAt_const

/-- The old C(x), despite its moving nonanalytic basepoint definition, is truly analytic. -/
theorem actualLowerCoefficient_parameter_analytic {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) : AnalyticAt ℂ (actualLowerCoefficient k) x := by
  let w : ℂ := lowerMatrixBasePoint k x
  have hw : verticalRadius k x < -w.im := (lowerMatrixBasePoint k x).property
  let v : LowerDomain k x := ⟨w, hw⟩
  have hPhase := phaseInverse_parameter_analytic
    (phaseInverse_annular_ready (lower_domain_size v)).1
  have hfixed := analyticAt_mat2_mul (actualSpectralAdj_path_analytic hx hPhase)
    (actualLowerPhaseMatrix_parameter_analytic hx hw)
  apply hfixed.congr
  filter_upwards [(verticalRadius_continuousAt hx).eventually_lt_const hw] with z hz
  exact actualLowerPhaseCoefficient_constant k z ⟨w, hz⟩

theorem actualLowerEntireMatrix_parameter_analytic {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    AnalyticAt ℂ (fun z => actualLowerEntireMatrix k z lam) x :=
  analyticAt_mat2_mul (actualSpectralPsi_path_analytic hx analyticAt_const)
    (actualLowerCoefficient_parameter_analytic hx)

/-- Exact corrected parameter derivative. Vanishing of its last factor remains OPEN. -/
theorem actualLowerEntireMatrix_parameter_hasDerivAt {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    HasDerivAt (fun z => actualLowerEntireMatrix k z lam)
      (actualLaxB k lam x * actualLowerEntireMatrix k x lam + actualSpectralPsi k x lam *
        (deriv (actualLowerCoefficient k) x - actualLaxB k 0 x * actualLowerCoefficient k x))
      x := by
  have hp := actualSpectralPsi_parameter_compatibility hx lam
  have hc := (actualLowerCoefficient_parameter_analytic hx).differentiableAt.hasDerivAt
  apply (mat2_hasDerivAt_mul hp hc).congr_deriv
  dsimp only [actualLowerEntireMatrix]
  noncomm_ring

theorem actualLowerEntireMatrix_parameter_defect {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    deriv (fun z => actualLowerEntireMatrix k z lam) x -
        actualLaxB k lam x * actualLowerEntireMatrix k x lam =
      actualSpectralPsi k x lam * (deriv (actualLowerCoefficient k) x -
        actualLaxB k 0 x * actualLowerCoefficient k x) := by
  rw [(actualLowerEntireMatrix_parameter_hasDerivAt hx lam).deriv]
  abel

/-- SAME original lower W/C/Y, with the original regular parameter only. -/
theorem actual_same_lower_frame_parameter_holomorphy (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    AnalyticAt ℂ (actualLowerCoefficient k) x ∧
      (∀ lam : ℂ, AnalyticAt ℂ (fun z => actualLowerEntireMatrix k z lam) x ∧
        deriv (fun z => actualLowerEntireMatrix k z lam) x -
            actualLaxB k lam x * actualLowerEntireMatrix k x lam =
          actualSpectralPsi k x lam * (deriv (actualLowerCoefficient k) x -
            actualLaxB k 0 x * actualLowerCoefficient k x)) ∧
      ∀ w : LowerDomain k x,
        AnalyticAt ℂ (fun z => lowerAmbient k z (actualLowerMatrix k z) w) x :=
  ⟨actualLowerCoefficient_parameter_analytic hx,
    fun lam => ⟨actualLowerEntireMatrix_parameter_analytic hx lam,
      actualLowerEntireMatrix_parameter_defect hx lam⟩,
    fun w => actualLowerMatrix_parameter_analytic hx w.property⟩

end WP.Analysis.PainleveLowerActual
