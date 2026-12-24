import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEmbeddedCyclicGreenCutout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCuspRadialPlateaus
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff

/-! A cutoff localized in a deeper original cusp still has its exact
physical value on the complete standard cusp chart. -/

noncomputable section
set_option autoImplicit false
open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Restricting an original cusp to a deeper cap preserves the same
physical cutoff formula throughout its quarter-displacement chart. -/
theorem actual_deep_cusp_green_cutoff_on_quarter
    (c : ParabolicCuspClass Γ) (d m e : ℝ) (he : 0 < e) (hem : e < m)
    (hmd : m < d) (hd : d ≤ 1 / 4) (χ : OrbitSurface Γ → ℝ)
    (hSupp : tsupport χ ⊆ cuspClassRegionAt Γ d c)
    (hOn : ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val d,
      χ (OrbitSurface.projection Γ x) =
        physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
          ((classUnitFrame Γ c)⁻¹ • x).im) :
    ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val (1 / 4),
      χ (OrbitSurface.projection Γ x) =
        physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
          ((classUnitFrame Γ c)⁻¹ • x).im := by
  intro x hx
  let γ := (cuspClassPrimitive Γ c).val
  have hm : 0 < m := he.trans hem
  have hd₀ : 0 < d := hm.trans hmd
  by_cases hxd : x ∈ displacementRegion γ d
  · exact hOn x hxd
  have hxQ : OrbitSurface.projection Γ x ∉ cuspClassRegionAt Γ d c := by
    rw [cuspClassRegionAt_representative]
    rintro ⟨y,hyd,hyx⟩
    have hy : y ∈ displacementRegion γ (1 / 4) :=
      hyd.trans_le (mul_le_mul_of_nonneg_left hd (by norm_num))
    obtain ⟨g,hg⟩ := original_parabolic_displacement_cutout_fibres γ
      (cuspClassPrimitive Γ c).property (1 / 4) le_rfl y hy x hx hyx
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
    have hAct : (γ : SL(2, ℝ)) ^ n • y = x := by
      change (((g : Γ) : SL(2, ℝ)) • y) = x at hg
      rw [← hn,Subgroup.coe_zpow] at hg
      exact hg
    exact hxd (hAct ▸ ((zpow_mem_displacementRegion γ d n y).mpr hyd))
  have hZero : χ (OrbitSurface.projection Γ x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hxQ (hSupp h))
  have hBound : ((classUnitFrame Γ c)⁻¹ • x).im ≤ uniformHeight d := by
    apply le_of_not_gt
    intro h
    exact hxd ((classUnitFrame_displacement_iff Γ c x d hd₀).mpr h)
  have hAB : uniformHeight m < uniformHeight e := by
    unfold uniformHeight
    exact one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hem) (by norm_num))
  have hDm : uniformHeight d ≤ uniformHeight m := by
    unfold uniformHeight
    exact (one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hmd) (by norm_num))).le
  rw [hZero,(physical_end_cutoffs_left hAB (hBound.trans hDm)).1]

end WP.V5.Spectral.SchulzeExact
