import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualPrintedMatrixPrecision
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Parameter analyticity of the literal phase and residual, and a true common tail. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

@[fun_prop] lemma analyticAt_mat2_mul {f g : ℂ → Mat2} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun z => f z * g z) x := by
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun l _ =>
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf i) l).mul
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hg l) j))

@[fun_prop] lemma infinityFCoefficient_parameter_analytic {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (r : Fin 5) :
    AnalyticAt ℂ (fun z => infinityFCoefficient k z r) x := by
  have hy := (actualKapaevY_analytic_iff k x).mpr hx
  have hz := hy.deriv
  have hH : AnalyticAt ℂ (actualKapaevH k) x := by unfold actualKapaevH; fun_prop
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  all_goals
    dsimp only [infinityFCoefficient, sigma3, sigma1, sigmaJ, Matrix.cons_val,
      Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val]
    fun_prop

lemma infinityECoefficient_parameter_analytic {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (r : Fin 5) :
    AnalyticAt ℂ (fun z => infinityECoefficient k z r) x := by
  have hy := (actualKapaevY_analytic_iff k x).mpr hx
  have hz := hy.deriv
  have hf := infinityFCoefficient_parameter_analytic hx
  have h1 : AnalyticAt ℂ (fun z => (-2 * actualKapaevY k z) • sigmaJ) x := by fun_prop
  have h0 : AnalyticAt ℂ (fun z => -deriv (actualKapaevY k) z • sigma1) x := by fun_prop
  have hm : AnalyticAt ℂ (fun z => (z / 2 + actualKapaevY k z ^ 2) • (sigma3 - sigmaJ)) x := by
    fun_prop
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  all_goals
    dsimp only [infinityECoefficient, Matrix.cons_val]
    fun_prop (disch := assumption)

lemma actualTailBounds_continuousAt {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) :
    ContinuousAt (infinityFBound k) x ∧ ContinuousAt (infinityEBound k) x := by
  constructor
  · exact tendsto_finsetSum Finset.univ (fun r _ =>
      (infinityFCoefficient_parameter_analytic hx r).continuousAt.norm)
  · exact tendsto_finsetSum Finset.univ (fun r _ =>
      (infinityECoefficient_parameter_analytic hx r).continuousAt.norm)

lemma verticalRadius_continuousAt {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) :
    ContinuousAt (verticalRadius k) x := by
  have hF := (actualTailBounds_continuousAt hx).1
  have hE := (actualTailBounds_continuousAt hx).2
  unfold verticalRadius verticalThreshold phaseInverseRadius phaseInverseThreshold
    infinityTailRadius phaseResidualBound
  fun_prop

lemma phaseInverse_parameter_analytic {x w : ℂ}
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) :
    AnalyticAt ℂ (fun z => actualPhaseInverse z w) x := by
  have hε : AnalyticAt ℂ (fun z => phaseEpsilon z w) x := by
    unfold phaseEpsilon
    fun_prop
  exact (analyticAt_const.mul ((quinticBranch_spec he).1.comp
    (f := fun z : ℂ => phaseEpsilon z w) hε)).pow 2

lemma exists_common_parameter_tail {k : ℤ} {x₀ : ℂ}
    (hx : x₀ ∈ actualKapaevRegularSet k) {R : ℝ} (hR : verticalRadius k x₀ < R) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ closedBall x₀ (2 * r) ⊆ actualKapaevRegularSet k ∧
      ∀ x ∈ closedBall x₀ (2 * r), verticalRadius k x < R ∧ phaseResidualBound k x ≤ L := by
  have hRad := (verticalRadius_continuousAt hx).eventually_lt_const hR
  have hL : ContinuousAt (phaseResidualBound k) x₀ :=
    ((actualTailBounds_continuousAt hx).2).const_mul 384
  have hLb := hL.eventually_lt_const (lt_add_one (phaseResidualBound k x₀))
  have hReg : ∀ᶠ z in 𝓝 x₀, z ∈ actualKapaevRegularSet k :=
    (actualKapaevRegularSet_isOpen k).mem_nhds hx
  have hAll := hReg.and (hRad.and hLb)
  obtain ⟨e, he, hs⟩ := Metric.mem_nhds_iff.mp hAll
  let r : ℝ := e / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : closedBall x₀ (2 * r) ⊆ ball x₀ e :=
    closedBall_subset_ball (by dsimp [r]; linarith)
  refine ⟨r, phaseResidualBound k x₀ + 1, hr, by
    linarith [phaseResidualBound_nonneg k x₀], fun x h => (hs (hsub h)).1, ?_⟩
  intro x h
  exact ⟨(hs (hsub h)).2.1, (hs (hsub h)).2.2.le⟩

lemma branchRoot_path_analytic {g : ℂ → ℂ} {x : ℂ}
    (hg : AnalyticAt ℂ g x) (hs : g x ∈ slitPlane) :
    AnalyticAt ℂ (fun z => branchRoot (g z)) x :=
  hg.cpow analyticAt_const hs

lemma infinityF5_path_analytic {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) (hs : g x ∈ slitPlane) :
    AnalyticAt ℂ (fun z => infinityF5 k z (g z)) x := by
  have ht := branchRoot_path_analytic hg hs
  have ht0 := branchRoot_ne_zero (slitPlane_ne_zero hs)
  apply analyticAt_const.add
  exact Finset.analyticAt_fun_sum _ fun r _ =>
    ((ht.pow (r.val + 1)).inv (pow_ne_zero _ ht0)).smul
      (infinityFCoefficient_parameter_analytic hx r)

lemma analyticAt_mat2_det {f : ℂ → Mat2} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun z => Matrix.det (f z)) x := by
  have he i j := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf i) j
  convert! ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0)) using 1
  funext z
  exact Matrix.det_fin_two (f z)

lemma analyticAt_mat2_adjugate {f : ℂ → Mat2} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun z => Matrix.adjugate (f z)) x := by
  have he i j := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf i) j
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.adjugate_fin_two]
  all_goals first | exact he _ _ | exact (he _ _).neg

lemma infinityF5Inv_path_analytic {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) (hs : g x ∈ slitPlane)
    (hd : Matrix.det (infinityF5 k x (g x)) ≠ 0) :
    AnalyticAt ℂ (fun z => infinityF5Inv k z (g z)) x := by
  have hf := infinityF5_path_analytic hx hg hs
  exact ((analyticAt_mat2_det hf).inv hd).smul (analyticAt_mat2_adjugate hf)

lemma infinityE5_path_analytic {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) (hs : g x ∈ slitPlane) :
    AnalyticAt ℂ (fun z => infinityE5 k z (g z)) x := by
  have ht := branchRoot_path_analytic hg hs
  have ht0 := branchRoot_ne_zero (slitPlane_ne_zero hs)
  have ha := Finset.analyticAt_fun_sum Finset.univ (fun (r : Fin 5) _ =>
    ((ht.pow (r.val + 3)).inv (pow_ne_zero _ ht0)).smul
      (infinityECoefficient_parameter_analytic hx r))
  apply ha.congr
  filter_upwards [hg.continuousAt.eventually_ne (slitPlane_ne_zero hs)] with z hz
  exact (infinityE5_exact_laurent k z hz).symm

lemma pulledPhaseResidual_parameter_analytic {k : ℤ} {x w : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (hw : verticalRadius k x < w.im) :
    AnalyticAt ℂ (fun z => pulledPhaseResidual k z w) x := by
  let v : VerticalDomain k x := ⟨w, hw⟩
  have hs : w ∈ slitPlane := Or.inr (vertical_domain_im v).ne'
  have hr := phaseInverse_annular_ready (vertical_domain_size v)
  have hl := phaseInverse_parameter_analytic hr.1
  have hsl := verticalPhase_slit v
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
    (infinityF5Inv_path_analytic hx hl hsl (verticalPhase_F5_det_ne_zero v))
    (infinityE5_path_analytic hx hl hsl)
  apply (hp.smul hres).congr
  have hnear := (verticalRadius_continuousAt hx).eventually_lt_const hw
  filter_upwards [hnear] with z hz
  have hrz := phaseInverse_annular_ready (vertical_domain_size (⟨w, hz⟩ : VerticalDomain k z))
  rw [pulledPhaseResidual, (actualPhaseInverse_hasDerivAt_slit hs hrz.1).deriv]
  rfl

end WP.Analysis.PainleveVerticalActual

