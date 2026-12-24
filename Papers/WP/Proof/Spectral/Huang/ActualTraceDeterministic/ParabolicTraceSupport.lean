import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.NativeCuspConjugacy
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicClassIndex

/-! Only a finite common set of signed cusp powers can contribute anywhere
to the periodized kernel on the original retained quotient. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.AmbientSpectral

open WP.V5.Local WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.DetectorProof WP.V5.Spectral.UniformCusps
open Set
open scoped UpperHalfPlane MatrixGroups

variable {Γ : Representation.SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : DiscreteTopology C.lift.group := C.discrete

/-- A nonzero supported kernel value for a conjugate of a cusp power on the
actual retained quotient forces the printed finite translation cutoff. -/
theorem source_retained_cusp_power_bound (f : ℝ → ℝ)
    (T Y : ℝ) (hT : 0 ≤ T) (hSupp : ∀ u > T, f u = 0)
    (i : Fin C.atlas.count) (k : ℤ) (g : C.lift.group) (z : ℍ)
    (hz : OrbitSurface.projection C.lift.group z ∈ retainedSourceCuspLocus C Y)
    (hnz : radialKernel f (dist z ((g * (C.atlas.generator i) ^ k * g⁻¹ : C.lift.group) • z)) ≠ 0) :
    |(k:ℝ)| ≤ 2*Y*Real.sinh (T/2) := by
  let P := C.atlas.scaling i
  let a := C.atlas.generator i
  let w := (P⁻¹ : SL(2,ℝ)) • ((g⁻¹ : C.lift.group) • z)
  have hw : P • w = (g⁻¹ : C.lift.group) • z := by simp [w]
  have hY : w.im ≤ Y := by
    by_contra! h
    apply hz
    have hProj : OrbitSurface.projection C.lift.group (P • w) =
        OrbitSurface.projection C.lift.group z := by
      rw [hw,OrbitSurface.projection_smul]
    rw [← hProj]
    refine mem_iUnion.mpr ⟨i,P • w,⟨w,h,rfl⟩,rfl⟩
  have hHg : (g : C.lift.group) • (P • w) = z := by rw [hw,smul_inv_smul]
  have hIso (u v : ℍ) : dist (g • u) (g • v) = dist u v :=
    (isometry_smul ℍ (g:SL(2,ℝ))).dist_eq u v
  have hD : dist z ((g*a^k*g⁻¹ : C.lift.group) • z) =
      2*Real.arsinh (|(k:ℝ)|/(2*w.im)) := by
    rw [← hHg, mul_smul, mul_smul, inv_smul_smul,hIso]
    change dist (P • w) (((a^k : C.lift.group):SL(2,ℝ)) • (P • w)) = _
    rw [Subgroup.coe_zpow,framed_parabolic_zpow P a 1
      (generator_signed_frame C i),mul_one,(isometry_smul ℍ P).dist_eq,horizontal_displacement]
  change radialKernel f (dist z ((g*a^k*g⁻¹ : C.lift.group) • z)) ≠ 0 at hnz
  rw [hD] at hnz
  have hR : 2*Real.arsinh (|(k:ℝ)|/(2*w.im)) < T := by
    exact lt_of_not_ge (fun h => hnz (radialKernel_zero_outside f T hSupp h))
  have hS : |(k:ℝ)| / (2*w.im) ≤ Real.sinh (T/2) := by
    have hu : Real.arsinh (|(k:ℝ)|/(2*w.im)) ≤ T/2 := by linarith only [hR]
    simpa only [Real.sinh_arsinh] using Real.sinh_le_sinh.mpr hu
  have hL := (div_le_iff₀ (mul_pos (by norm_num) w.im_pos)).mp hS
  have hSN : 0 ≤ Real.sinh (T/2) := Real.sinh_nonneg_iff.mpr (div_nonneg hT (by norm_num))
  calc
    |(k:ℝ)| ≤ Real.sinh (T/2) * (2*w.im) := hL
    _ ≤ Real.sinh (T/2) * (2*Y) := by gcongr
    _ = _ := by ring

end WP.V5.AmbientSpectral
