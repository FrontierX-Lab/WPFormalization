import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.LocallyFinite
import Papers.WP.Proof.Geometry.ActualFilledCapWeight.Physical
import Papers.WP.Proof.Geometry.ActualFilledNormal.NormalizedCuspDiskMap
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.CoordinateGerms

/-! The canonical chart at any true parabolic center has the original stock
tensor, and it agrees with the old-point multiplier on its entire overlap.
Neither the old quotient nor the class catalogue has to be finite. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.FilledWeightCocycle
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspCenterTransition
open WP.V5.Spectral.ActualFilledNormal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem class_center_coordinate_projection (c : ParabolicCuspClass Γ) (z : ℍ)
    (hz : z ∈ displacementRegion (cuspClassPrimitive Γ c).val fillCut) :
    centerFilledChart Γ c (oldPoint Γ (OrbitSurface.projection Γ z)) =
      upstairsCuspQ (cuspClassFrame Γ c) (cuspClassShift Γ c) z := by
  let a := (cuspClassPrimitive Γ c).val
  let P := cuspClassFrame Γ c
  let b := cuspClassShift Γ c
  have hb : b ≠ 0 := cuspClassShift_ne_zero Γ c
  have hf := cuspClassFrame_form Γ c
  have hu := (projection_mem_cyclicCusp a fillCut z).mpr hz
  let q := cyclicCuspDiskHomeomorph P a b hf hb fillCut fillCut_pos ⟨_,hu⟩
  have hπ : classDiskMap Γ fillCut fillCut_pos c q = OrbitSurface.projection Γ z :=
    cuspDiskInclusion_projection Γ a P b hf hb fillCut fillCut_pos z hz
  have hq : q.val = upstairsCuspQ P b z :=
    cyclicCuspDiskHomeomorph_projection P a b hf hb fillCut fillCut_pos z hz
  rw [← hπ,centerFilledChart_oldF, hq]

private lemma centerWeight_upstairs_norm (P : SL(2, ℝ)) {b : ℝ} (hb : b ≠ 0) (z : ℍ) :
    centerWeight (upstairsCuspQ P b z) * ((2*Real.pi)^2*‖upstairsCuspQ P b z‖^2) =
      (WP.V5.Spectral.CuspDisk.density capCircumference
        ((P⁻¹ • z).im / |b| - uniformHeight normInnerCut))^2 := by
  let t := (P⁻¹ • z).im / |b| - uniformHeight normInnerCut
  let v : ℂ := (capRadius : ℂ) * expPhysical (0,t)
  have hN : ‖upstairsCuspQ P b z‖ = ‖v‖ := by
    rw [show ‖upstairsCuspQ P b z‖ = Real.exp (-2*Real.pi*(P⁻¹ • z).im / |b|) from
      Function.Periodic.norm_qParam _ _]
    dsimp only [v]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg capRadius_positive.le,
      expPhysical_norm]
    change _ = cuspDiskRadius normInnerCut * Real.exp (-2*Real.pi*t)
    rw [← WP.V5.Spectral.PositiveCuspDisk.physical_cut_radius normInnerCut normInnerCut_pos,← Real.exp_add]
    congr 1
    dsimp only [t]
    field_simp [abs_ne_zero.mpr hb]
    ring
  rw [original_centerWeight_eq_of_norm_eq hN,hN]
  simpa only [mul_one,v,t] using centerWeight_physical_pullback (1 : ℂ) norm_one (0,t)

/-- The actual stock center chart and the actual old-point tensor agree at
every old point of that chart, including all parts of its unmodified collar.
The scale is the width of the selected actual primitive representative. -/
theorem class_center_tensor_projection (c : ParabolicCuspClass Γ) (z : ℍ)
    (hz : z ∈ displacementRegion (cuspClassPrimitive Γ c).val fillCut) :
    let P := cuspClassFrame Γ c
    let b := cuspClassShift Γ c
    centerWeight (upstairsCuspQ P b z) * ((2*Real.pi/|b|)^2 * ‖upstairsCuspQ P b z‖^2) =
      groupModifiedOldFactor Γ (OrbitSurface.projection Γ z) / ((P⁻¹ • z).im)^2 := by
  intro P b
  have hb : b ≠ 0 := cuspClassShift_ne_zero Γ c
  let x := OrbitSurface.projection Γ z
  let γ := (cuspClassPrimitive Γ c).val
  have hz' : z ∈ displacementRegion γ (1/4) :=
    (show dist z ((γ : SL(2, ℝ)) • z) < 2*fillCut from hz).trans_le
      (mul_le_mul_of_nonneg_left fillCut_small (by norm_num))
  have hOuter : x ∈ cuspClassRegionAt Γ (1/4) c := by
    rw [cuspClassRegionAt_representative]
    exact ⟨z,hz',rfl⟩
  rw [groupModifiedOldFactor,
    WP.V5.Spectral.GlobalCollarFactor.groupGlobalFactor_eq_one_on_cuspClass Γ (1/4) le_rfl c x hOuter,
    mul_one,groupCapFactor_at_actual_cusp Γ c x hOuter,
    classCapFactor,dite_eq_left hOuter,groupCuspHeight_frame Γ c z hz' hOuter]
  change centerWeight (upstairsCuspQ P b z) * ((2*Real.pi/|b|)^2 * ‖upstairsCuspQ P b z‖^2) =
    heightRatio ((P⁻¹ • z).im / |b|) / ((P⁻¹ • z).im)^2
  rw [div_pow,show centerWeight (upstairsCuspQ P b z) *
      ((2*Real.pi)^2 / |b|^2 * ‖upstairsCuspQ P b z‖^2) =
      (centerWeight (upstairsCuspQ P b z) * ((2*Real.pi)^2 * ‖upstairsCuspQ P b z‖^2)) / |b|^2 by ring,
    centerWeight_upstairs_norm P hb z,heightRatio]
  have hScale (d y b₀ : ℝ) (hy : y ≠ 0) (hb₀ : b₀ ≠ 0) :
      d^2 / b₀^2 = (d * (y / b₀))^2 / y^2 := by
    field_simp [hy,hb₀]
  exact hScale _ _ _ (P⁻¹ • z).im_ne_zero (abs_ne_zero.mpr hb)

end WP.V5.Spectral.FilledWeightCocycle
