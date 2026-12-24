import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CuspCutoffBandProfile
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalEisensteinContinuousRepresentative

/-! Sharp Maaß–Selberg subtraction removes the same literal physical
cusp constant terms, with the actual period-one altitude. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

/-- The actual height power above the specified sharp truncation. -/
def originalHardCuspProfile (s : ℂ) (T y : ℝ) : ℂ :=
  if T<y then (y:ℂ)^s else 0

/-- A single original sharp cusp wave on the quotient. -/
def originalHardCuspWave (j : Fin C.count) (s : ℂ) (T : ℝ) : ActualPDE.Surface Γ→ℂ :=
  cuspProfile Γ C j (originalHardCuspProfile s T)

/-- The sharp original wave on each exact physical width-one period. -/
theorem original_hard_cusp_wave_at_height
    (i j : Fin C.count) (s : ℂ) {T : ℝ} (hT : C.height j<T)
    (x : ℝ) (hx : x∈Ico (0:ℝ) 1) (y : {y : ℝ // 0<y}) (hy : C.height i<y.val) :
    originalHardCuspWave Γ C j s T (Cusps.horocyclePoint Γ (C.scaling i) x y)=
      if i=j then originalHardCuspProfile s T y.val else 0 := by
  have hZero (r : ℝ) (hr : r≤T) : originalHardCuspProfile s T r=0 :=
    ite_eq_right (not_lt.mpr hr)
  by_cases h : i=j
  · subst i
    rw [if_pos rfl]
    exact cuspProfile_deep_horocycle Γ C j _ hT hZero x y hy
  · rw [if_neg h]
    apply cuspProfile_zero_of_outside_native_tail Γ C j _ hT hZero
    intro hJ
    have hI : Cusps.horocyclePoint Γ (C.scaling i) x y∈
        range (Cusps.tailMap Γ (C.scaling i) (C.height i) (C.height_pos i)) :=
      ⟨⟨(x,y.val),hx,hy⟩,rfl⟩
    exact Set.disjoint_left.mp (C.disjoint i j h) hI hJ

/-- The hard and smooth original waves coincide below and above their
physical transition band. -/
theorem original_hard_cusp_profile_sub_smooth_zero_outside
    (s : ℂ) {T y : ℝ} (hy : y∉Ioc T (T+1)) :
    originalHardCuspProfile s T y-incomingCuspRadialProfile s T y=0 := by
  by_cases h : y≤T
  · rw [originalHardCuspProfile,if_neg (not_lt.mpr h),incomingCuspRadialProfile_zero s h,sub_self]
  · have hY : T+1≤y := (lt_of_not_ge (fun hY => hy ⟨lt_of_not_ge h,hY⟩)).le
    rw [originalHardCuspProfile,if_pos (lt_of_not_ge h),incomingCuspRadialProfile_eq_power s hY,sub_self]

/-- The actual sharply truncated Eisenstein row uses the computed
scattering matrix and the same physical chart coordinates. -/
def originalSharpEisenstein
    (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ) (j : Fin C.count) (s : ℂ) (T : ℝ)
    (p : ActualPDE.Surface Γ) : ℂ :=
  E j s p-originalHardCuspWave Γ C j s T p-
    ∑ i,scatteringMatrix Γ C E s i j*originalHardCuspWave Γ C i (1-s) T p

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
