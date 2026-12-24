import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSameMatrixParameter

/-! Parameter holomorphy of the SAME constant and entire frame; the exact remaining defect. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma picardTerm_path_analytic {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) (n : ℕ) :
    AnalyticAt ℂ (fun z => picardTerm k z n (g z)) x := by
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  have he : (fun z => picardTerm k z n (g z) i j) = fun z =>
      ∑ m ∈ Finset.range (3 * n + 1), (picardPolynomial k z n i j).coeff m * g z ^ m :=
    funext (fun z => picardTerm_fixed_range k z n (g z) i j)
  rw [he]
  exact Finset.analyticAt_fun_sum _ (fun m _ =>
    (picardPolynomial_coeff_analytic hx n m i j).mul (hg.pow m))

/-- Moving spectral arguments are handled by the actual finite polynomials and their majorant. -/
lemma actualSpectralPsi_path_analytic {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun z => actualSpectralPsi k z (g z)) x := by
  obtain ⟨r, B, hr, _hB, hReg, hCoeff⟩ := exists_actual_parameter_disc hx
  have hBall : ∀ᶠ z in 𝓝 x, z ∈ ball x (2 * r) := ball_mem_nhds x (by positivity)
  have hNorm := hg.continuousAt.norm.eventually_lt_const (lt_add_one ‖g x‖)
  obtain ⟨e, he, hs⟩ := Metric.mem_nhds_iff.mp
    (hBall.and (hg.eventually_analyticAt.and hNorm))
  let M : ℝ := ‖g x‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hd : DifferentiableOn ℂ (fun z => actualSpectralPsi k z (g z)) (ball x e) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (spectral_real_majorant_summable (parameterBudget B M * M))
      (fun n z hz => (picardTerm_path_analytic
        (hReg (ball_subset_closedBall (hs hz).1)) (hs hz).2.1 n).differentiableAt
          |>.differentiableWithinAt) isOpen_ball
    intro n z hz
    exact picardTerm_uniform_majorant hM
      (hCoeff z (ball_subset_closedBall (hs hz).1)) n (hs hz).2.2.le
  exact hd.analyticOnNhd isOpen_ball x (mem_ball_self he)

lemma actualSpectralAdj_path_analytic {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun z => actualSpectralAdj k z (g z)) x := by
  have he : (fun z => actualSpectralAdj k z (g z)) =
      fun z => Matrix.adjugate (actualSpectralPsi k z (g z)) :=
    funext (fun z => actualSpectralAdj_eq_adjugate k z (g z))
  rw [he]
  exact analyticAt_mat2_adjugate (actualSpectralPsi_path_analytic hx hg)

lemma branchGauge_path_analytic {g : ℂ → ℂ} {x : ℂ}
    (hg : AnalyticAt ℂ g x) (hs : g x ∈ slitPlane) :
    AnalyticAt ℂ (fun z => branchGauge (g z)) x := by
  have hq : AnalyticAt ℂ (fun z => branchQuarter (g z)) x := hg.cpow analyticAt_const hs
  have hq0 := branchQuarter_ne_zero (slitPlane_ne_zero hs)
  apply analyticAt_mat2_mul _ analyticAt_const
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · exact hq
  · exact analyticAt_const
  · exact analyticAt_const
  · exact hq.inv hq0

lemma actualGF_path_analytic {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) (hs : g x ∈ slitPlane) :
    AnalyticAt ℂ (fun z => actualGF k z (g z)) x :=
  analyticAt_mat2_mul (branchGauge_path_analytic hg hs) (infinityF5_path_analytic hx hg hs)

lemma actualPhaseMatrix_parameter_analytic {k : ℤ} {x w : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (hw : verticalRadius k x < w.im) :
    AnalyticAt ℂ (fun z => actualPhaseMatrix k z w) x := by
  let v : VerticalDomain k x := ⟨w, hw⟩
  have hPhase := phaseInverse_parameter_analytic
    (phaseInverse_annular_ready (vertical_domain_size v)).1
  exact analyticAt_mat2_mul
    (analyticAt_mat2_mul (actualGF_path_analytic hx hPhase (verticalPhase_slit v))
      (actualVerticalMatrix_parameter_analytic hx hw)) analyticAt_const

/-- The old C(x), despite its moving nonanalytic basepoint definition, is truly analytic. -/
theorem actualVerticalCoefficient_parameter_analytic {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) : AnalyticAt ℂ (actualVerticalCoefficient k) x := by
  let w : ℂ := verticalMatrixBasePoint k x
  have hw : verticalRadius k x < w.im := (verticalMatrixBasePoint k x).property
  let v : VerticalDomain k x := ⟨w, hw⟩
  have hPhase := phaseInverse_parameter_analytic
    (phaseInverse_annular_ready (vertical_domain_size v)).1
  have hfixed := analyticAt_mat2_mul (actualSpectralAdj_path_analytic hx hPhase)
    (actualPhaseMatrix_parameter_analytic hx hw)
  apply hfixed.congr
  filter_upwards [(verticalRadius_continuousAt hx).eventually_lt_const hw] with z hz
  exact actualPhaseCoefficient_constant k z ⟨w, hz⟩

theorem actualEntireMatrix_parameter_analytic {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    AnalyticAt ℂ (fun z => actualEntireMatrix k z lam) x :=
  analyticAt_mat2_mul (actualSpectralPsi_path_analytic hx analyticAt_const)
    (actualVerticalCoefficient_parameter_analytic hx)

/-- Exact corrected parameter derivative. Vanishing of its last factor remains OPEN. -/
theorem actualEntireMatrix_parameter_hasDerivAt {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    HasDerivAt (fun z => actualEntireMatrix k z lam)
      (actualLaxB k lam x * actualEntireMatrix k x lam + actualSpectralPsi k x lam *
        (deriv (actualVerticalCoefficient k) x - actualLaxB k 0 x * actualVerticalCoefficient k x))
      x := by
  have hp := actualSpectralPsi_parameter_compatibility hx lam
  have hc := (actualVerticalCoefficient_parameter_analytic hx).differentiableAt.hasDerivAt
  apply (mat2_hasDerivAt_mul hp hc).congr_deriv
  dsimp only [actualEntireMatrix]
  noncomm_ring

theorem actualEntireMatrix_parameter_defect {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    deriv (fun z => actualEntireMatrix k z lam) x -
        actualLaxB k lam x * actualEntireMatrix k x lam =
      actualSpectralPsi k x lam * (deriv (actualVerticalCoefficient k) x -
        actualLaxB k 0 x * actualVerticalCoefficient k x) := by
  rw [(actualEntireMatrix_parameter_hasDerivAt hx lam).deriv]
  abel

/-- SAME original W/C/Y, normal actual regular parameter only; no flatness input or conclusion. -/
theorem actual_same_frame_parameter_holomorphy (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    AnalyticAt ℂ (actualVerticalCoefficient k) x ∧
      (∀ lam : ℂ, AnalyticAt ℂ (fun z => actualEntireMatrix k z lam) x ∧
        deriv (fun z => actualEntireMatrix k z lam) x -
            actualLaxB k lam x * actualEntireMatrix k x lam =
          actualSpectralPsi k x lam * (deriv (actualVerticalCoefficient k) x -
            actualLaxB k 0 x * actualVerticalCoefficient k x)) ∧
      ∀ w : VerticalDomain k x,
        AnalyticAt ℂ (fun z => verticalAmbient k z (actualVerticalMatrix k z) w) x :=
  ⟨actualVerticalCoefficient_parameter_analytic hx,
    fun lam => ⟨actualEntireMatrix_parameter_analytic hx lam,
      actualEntireMatrix_parameter_defect hx lam⟩,
    fun w => actualVerticalMatrix_parameter_analytic hx w.property⟩

end WP.Analysis.PainleveVerticalActual
