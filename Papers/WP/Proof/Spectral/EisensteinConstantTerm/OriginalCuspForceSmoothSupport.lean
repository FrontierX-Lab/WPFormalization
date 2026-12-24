import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticActualCuspForce

/-! The actual compact cusp force is smooth on the original quotient and
vanishes in each other cusp and above the original physical seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving

private theorem incoming_radial_defect_zero (s : ℂ) {T y : ℝ} (hy : y∉Icc T (T+1)) :
    incomingCuspRadialDefect s T y=0 := by
  obtain ⟨h₁,h₂⟩ := incomingCuspDefect_coefficients_zero_outside hy
  simp [incomingCuspRadialDefect,h₁,h₂]

private theorem incoming_radial_defect_smooth (s : ℂ) {T : ℝ} (hT : 0<T) :
    ContDiff ℝ (⊤ : ℕ∞) (incomingCuspRadialDefect s T) := by
  let χ (y : ℝ) := Real.smoothTransition (y-T)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχ' := (contDiff_infty_iff_deriv.mp hχ).2
  have hχ'' := (contDiff_infty_iff_deriv.mp hχ').2
  have hConst : ContDiff ℝ (⊤ : ℕ∞) (incomingCuspDefectConstant T) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).mul hχ'')).neg
  have hLin : ContDiff ℝ (⊤ : ℕ∞) (incomingCuspDefectLinear T) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).mul hχ')).neg
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y=0
  · subst y
    have h : incomingCuspRadialDefect s T =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds hT] with y hy
      exact incoming_radial_defect_zero s (fun hI => not_le_of_gt hy hI.1)
    exact contDiffAt_const.congr_of_eventuallyEq h
  · unfold incomingCuspRadialDefect complexLogHeightWave
    have hLog : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (Real.log z:ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (Real.contDiffAt_log.mpr hy)
    have hExpC : ContDiff ℂ (⊤ : ℕ∞) Complex.exp := Complex.contDiff_exp
    have hExp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp := hExpC.restrict_scalars ℝ
    exact ((hConst.contDiffAt).add (contDiffAt_const.mul hLin.contDiffAt)).mul
      (hExp.contDiffAt.comp y (contDiffAt_const.mul hLog))

variable (Γ : Subgroup SL(2,ℝ)) [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

theorem explicit_actual_cusp_force_smooth (j : Fin C.count) (s : ℂ) {T : ℝ}
    (hT : C.height j<T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ (explicitActualCuspForce Γ C j s T))
      UpperHalfPlane.upperHalfPlaneSet := by
  let b := (C.height j+T)/2
  have hb : C.height j<b := by dsimp [b]; linarith
  have hbT : b<T := by dsimp [b]; linarith
  exact cuspProfile_zeroExtendedLift_smooth Γ C j _ hb
    (fun y hy => incoming_radial_defect_zero s (fun h => not_le_of_gt (hy.trans_lt hbT) h.1))
    (incoming_radial_defect_smooth s ((C.height_pos j).trans hT))

/-- Every original compact force is zero at every point of every actual
cusp above the same physical cutoff band. -/
theorem explicit_actual_cusp_force_zero_on_high_horocycle
    (i j : Fin C.count) (s : ℂ) {T : ℝ} (hT : ∀ k,C.height k<T)
    (x : ℝ) (y : {y : ℝ // 0<y}) (hY : T+1<y.val) :
    explicitActualCuspForce Γ C j s T (Cusps.horocyclePoint Γ (C.scaling i) x y)=0 := by
  let b := (C.height j+T)/2
  have hb : C.height j<b := by dsimp [b]; linarith [hT j]
  have hbT : b<T := by dsimp [b]; linarith [hT j]
  have hy : C.height i<y.val := (hT i).trans ((lt_add_one T).trans hY)
  have hZero (y : ℝ) (hy : y≤b) : incomingCuspRadialDefect s T y=0 :=
    incoming_radial_defect_zero s (fun h => not_le_of_gt (hy.trans_lt hbT) h.1)
  by_cases h : i=j
  · subst i
    rw [explicitActualCuspForce,cuspProfile_deep_horocycle Γ C j _ hb hZero x y hy]
    exact incoming_radial_defect_zero s (fun h => not_le_of_gt hY h.2)
  · apply cuspProfile_zero_of_outside_native_tail Γ C j _ hb hZero
    intro hj
    have hi : Cusps.horocyclePoint Γ (C.scaling i) x y∈range
        (Cusps.tailMap Γ (C.scaling i) (C.height i) (C.height_pos i)) := by
      exact actual_cusp_point_mem_atlas_tail_of_height Γ C i (Cusps.upperPoint x y) (by
        simpa [Cusps.upperPoint] using hy)
    exact Set.disjoint_left.mp (C.disjoint i j h) hi hj

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
