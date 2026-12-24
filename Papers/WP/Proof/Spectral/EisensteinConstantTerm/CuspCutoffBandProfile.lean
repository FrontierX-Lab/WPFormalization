import Papers.WP.Proof.Spectral.EisensteinConstantTerm.IncomingCuspWave

/-! The initial cutoff wave has its exact radial profile throughout the
physical cusp band, including the smooth transition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2,ℝ)) [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

/-- Exact original incoming wave throughout the native width-one chart. -/
theorem original_incoming_cusp_wave_at_band_height
    (i j : Fin C.count) (s : ℂ) {T : ℝ} (hT : C.height j<T)
    (x : ℝ) (hx : x∈Ico (0:ℝ) 1) (y : {y : ℝ // 0<y})
    (hy : C.height i<y.val) :
    originalIncomingCuspWave Γ C j s T (Cusps.horocyclePoint Γ (C.scaling i) x y) =
      if i=j then incomingCuspRadialProfile s T y.val else 0 := by
  by_cases h : i=j
  · subst i
    rw [ite_eq_left rfl]
    exact cuspProfile_deep_horocycle Γ C j _ hT (fun _ => incomingCuspRadialProfile_zero s) x y hy
  · rw [ite_eq_right h]
    apply cuspProfile_zero_of_outside_native_tail Γ C j _ hT (fun _ => incomingCuspRadialProfile_zero s)
    intro hJ
    have hI : Cusps.horocyclePoint Γ (C.scaling i) x y∈
        range (Cusps.tailMap Γ (C.scaling i) (C.height i) (C.height_pos i)) :=
      ⟨⟨(x,y.val),hx,hy⟩,rfl⟩
    exact Set.disjoint_left.mp (C.disjoint i j h) hI hJ

/-- The physical angular mean throughout the transition equals precisely
the incoming one-variable cutoff profile in the matching cusp. -/
theorem original_incoming_cusp_wave_band_average
    (i j : Fin C.count) (s : ℂ) {T : ℝ} (hT : C.height j<T)
    (y : {y : ℝ // 0<y}) (hy : C.height i<y.val) :
    (∫ x in Icc (0:ℝ) 1, originalIncomingCuspWave Γ C j s T
      (Cusps.horocyclePoint Γ (C.scaling i) x y)) =
      if i=j then incomingCuspRadialProfile s T y.val else 0 := by
  rw [←restrict_Ico_eq_restrict_Icc]
  calc
    _ = ∫ _ in Ico (0:ℝ) 1, (if i=j then incomingCuspRadialProfile s T y.val else 0) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro x hx
      exact original_incoming_cusp_wave_at_band_height Γ C i j s hT x hx y hy
    _ = _ := by simp [integral_const]

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
