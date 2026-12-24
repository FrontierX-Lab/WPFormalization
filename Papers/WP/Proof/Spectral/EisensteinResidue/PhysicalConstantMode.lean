import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticRightIdentification
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticOutgoingCoefficient
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OutgoingCuspGraph

/-! The nonreal right physical constant mode is recorded in the literal
height variable and on the original width-one period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Filter Set MeasureTheory
open scoped Topology MatrixGroups UpperHalfPlane ENNReal ContDiff

namespace WP.V5.Stage1.RegularizedHeat.EisensteinResidue

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ

private theorem actual_horocycle_mode_at_height (u : Q→ℂ) (i : Fin C.count) {Y : ℝ}
    (hY : 0<Y) (r : ℝ) :
    (∫ x in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling i) x ⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩)) =
      actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r := by
  simp only [actualRadialCoefficient,actualCircleCoefficient,circleMode,Int.cast_zero,mul_zero,zero_mul,
    Complex.ofReal_zero,Complex.exp_zero,map_one,one_mul,intervalIntegral.integral_of_le zero_le_one]
  rw [restrict_Ioc_eq_restrict_Icc]
  congr 1
  funext t
  unfold actualLogCuspPullback Cusps.horocyclePoint
  have h : Cusps.upperPoint t ⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩ = logarithmicCuspPoint Y hY (r,t) := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [logarithmicCuspPoint,Cusps.upperPoint,←Complex.ofReal_exp]
  rw [h]

/-- The original normalized nonreal right wave has exactly its two native
height powers on every literal physical horocycle. -/
theorem exists_original_right_physical_constant_mode
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) {T Y : ℝ} (hT : C.height j<T) (hI : C.height i<Y)
    (hYT : T+1≤Y) (hY : 0<Y) :
    ∃ M : ℂ→ℂ,
      (∀ s, 1<s.re → M s=scatteringMatrix Γ C E s i j) ∧
      ∀ s : ℂ, 1/2<s.re → s.im≠0 → ∀ y : {y : ℝ // 0<y},
        (∫ x in Icc (0:ℝ) 1,E j s (Cusps.horocyclePoint Γ (C.scaling i) x y)) =
          (if i=j then (y.val:ℂ)^s else 0)+M s*(y.val:ℂ)^(1-s) := by
  obtain ⟨M,_,hInitial,hMode⟩ := exists_analytic_outgoing_scattering_entry Γ C hG E hE hArea i j
    hY hI hT hYT (original_atlas_strip_injOn Γ C i hI.le)
  refine ⟨M,hInitial,fun s hs hIm y => ?_⟩
  let r := Real.log (y.val/Y)
  have hR : Y*Real.exp r=y.val := by rw [Real.exp_log (div_pos y.property hY),mul_div_cancel₀ _ hY.ne']
  obtain ⟨hu,hPDE,hLp⟩ := original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea s hs hIm hT
  have hF := hMode s hs (actual_eisenstein_eigenvalue_resolvent Γ hG s hs hIm) (E j s) hu hPDE hLp r
  have hPower (t : ℂ) : (Y:ℂ)^t*Complex.exp (t*(r:ℂ))=(y.val:ℂ)^t := by
    have hExp : (Real.exp r : ℂ)^t = Complex.exp (t*(r:ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'),
        ←Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,mul_comm]
    rw [←hExp,←Complex.mul_cpow_ofReal_nonneg hY.le (Real.exp_pos _).le,←Complex.ofReal_mul,hR]
  have hYY : (⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩ : {y : ℝ // 0<y})=y := Subtype.ext hR
  have hRead := actual_horocycle_mode_at_height Γ C (E j s) i hY r
  rw [hYY] at hRead
  rw [hRead,hF]
  simp only [ite_mul,zero_mul,hPower]
  congr 1
  rw [mul_comm ((Y:ℂ)^(1-s)) (M s),mul_assoc,hPower]

/-- The compact cutoff contribution has an entire angular mean on every
horocycle in its actual cusp tail, for the literal period-one chart. -/
theorem original_actual_cutoff_horocycle_average (i j : Fin C.count) (s : ℂ)
    {T : ℝ} (hT : C.height j<T) (y : {y : ℝ // 0<y}) (hy : C.height i<y.val) :
    (∫ x in Icc (0:ℝ) 1,originalIncomingCuspWave Γ C j s T
      (Cusps.horocyclePoint Γ (C.scaling i) x y)) =
        if i=j then incomingCuspRadialProfile s T y.val else 0 := by
  rw [←restrict_Ico_eq_restrict_Icc]
  have hPoint (x : ℝ) (hx : x∈Ico (0:ℝ) 1) :
      originalIncomingCuspWave Γ C j s T (Cusps.horocyclePoint Γ (C.scaling i) x y) =
        if i=j then incomingCuspRadialProfile s T y.val else 0 := by
    by_cases h : i=j
    · subst i
      rw [ite_eq_left rfl]
      exact cuspProfile_deep_horocycle Γ C j _ hT (fun _ => incomingCuspRadialProfile_zero s) x y hy
    · rw [ite_eq_right h]
      apply cuspProfile_zero_of_outside_native_tail Γ C j _ hT (fun _ => incomingCuspRadialProfile_zero s)
      intro hJ
      have hI : Cusps.horocyclePoint Γ (C.scaling i) x y ∈
          range (Cusps.tailMap Γ (C.scaling i) (C.height i) (C.height_pos i)) :=
        ⟨⟨(x,y.val),hx,hy⟩,rfl⟩
      exact Set.disjoint_left.mp (C.disjoint i j h) hI hJ
  exact (setIntegral_congr_fun measurableSet_Ico hPoint).trans (by simp [integral_const])

#print axioms exists_original_right_physical_constant_mode
#print axioms original_actual_cutoff_horocycle_average

end WP.V5.Stage1.RegularizedHeat.EisensteinResidue
