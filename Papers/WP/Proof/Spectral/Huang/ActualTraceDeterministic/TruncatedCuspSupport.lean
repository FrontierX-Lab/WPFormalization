import Papers.WP.Proof.Geometry.ActualUniformCusps.Generators
import Papers.WP.Proof.Geometry.UnitCuspGeometry
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PeriodizedAbelKernel
import Papers.WP.Proof.Geometry.ParabolicHoroball

/-! The actual lifted truncation on the original width-one cusp frames.
This is the support step in Huang (5.32) and (5.35). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

namespace WP.V5.AmbientSpectral
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.DetectorProof
open Set
open scoped UpperHalfPlane MatrixGroups

variable {Γ : Representation.SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

private theorem source_labelled_generator_parabolic (j : Fin C.atlas.count) :
    C.atlas.generator j ∈ primitiveParabolics C.lift.group :=
  ⟨(generator_primitive C j).1,generator_abs_trace C j,(generator_primitive C j).2⟩

private theorem source_labelled_generators_distinct (i j : Fin C.atlas.count) (hij : i ≠ j) :
    ¬ ∃ b : C.lift.group, C.atlas.generator j =
        b * C.atlas.generator i * b⁻¹ ∨
          C.atlas.generator j = b * (C.atlas.generator i)⁻¹ * b⁻¹ := by
  rintro ⟨b,hb|hb⟩
  · exact C.peripheral.distinct _ _ (fun h => hij (C.labels.symm.injective h))
      ⟨C.lift.equivalence b,Or.inl (by
        simpa only [map_mul,map_inv,generator_peripheral] using congrArg C.lift.equivalence hb)⟩
  · exact C.peripheral.distinct _ _ (fun h => hij (C.labels.symm.injective h))
      ⟨C.lift.equivalence b,Or.inr (by
        simpa only [map_mul,map_inv,generator_peripheral] using congrArg C.lift.equivalence hb)⟩

/-- The strip between inverse height and cutoff height has no holes from
any removed lift, including a different lift of its own labelled cusp. -/
theorem source_cusp_middle_band_retained (Y : ℝ) (hY : 0 < Y)
    (i : Fin C.atlas.count) (z : ℍ) (hLower : Y⁻¹ ≤ z.im) (hUpper : z.im ≤ Y) :
    OrbitSurface.projection C.lift.group (C.atlas.scaling i • z) ∉
      ⋃ j : Fin C.atlas.count, OrbitSurface.projection C.lift.group ''
        ((fun w : ℍ => C.atlas.scaling j • w) '' {w : ℍ | Y < w.im}) := by
  intro h
  obtain ⟨j,_,⟨w,hw,rfl⟩,hp⟩ := mem_iUnion.mp h
  have hHigh : Y < w.im := hw
  let P := C.atlas.scaling i
  let Q := C.atlas.scaling j
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff C.lift.group _ _).mp hp
  change (a : SL(2,ℝ)) • (Q • w) = P • z at ha
  have hContr (hz : z.im ≤ w.im⁻¹) : False := by
    exact (inv_lt_inv₀ w.im_pos hY).mpr hHigh |>.not_ge (hLower.trans hz)
  by_cases hEq : j = i
  · subst j
    have hSame : (a : SL(2,ℝ)) • (P • w) = P • z := ha
    by_cases hpow : a ∈ Subgroup.zpowers (C.atlas.generator i)
    · obtain ⟨k,hk⟩ := hpow
      rw [← hk,Subgroup.coe_zpow,framed_parabolic_zpow P (C.atlas.generator i) 1
        (generator_signed_frame C i),mul_one] at hSame
      have hO := (isometry_smul ℍ P).injective hSame
      have hIm := congrArg UpperHalfPlane.im hO
      rw [UpperHalfPlane.vadd_im] at hIm
      exact hHigh.not_ge (hIm.trans_le hUpper)
    · have hIm := actual_unit_cusp_other_translate_height C.lift.group P
        (C.atlas.generator i) a (source_labelled_generator_parabolic C i)
        (generator_signed_frame C i) hpow w
      have hZ : inFrame P a • w = z := by
        unfold inFrame
        rw [mul_smul,mul_smul,hSame,inv_smul_smul]
      exact hContr (hZ ▸ hIm)
  · have hIm := actual_unit_cusp_distinct_translate_height C.lift.group Q P
      (C.atlas.generator j) (C.atlas.generator i) a
      (source_labelled_generator_parabolic C j) (source_labelled_generator_parabolic C i)
      (generator_signed_frame C j) (generator_signed_frame C i)
      (source_labelled_generators_distinct C j i hEq) w
    have hZ : ((P⁻¹ * (a : SL(2,ℝ)) * Q) • w) = z := by
      rw [mul_smul,mul_smul,ha,inv_smul_smul]
    exact hContr (hZ ▸ hIm)

/-- The original kernel for a nonzero cusp translation has support above
the inverse-height boundary at the common cutoff. -/
theorem parabolic_translation_radial_kernel_zero_below (f : ℝ → ℝ)
    (T Y : ℝ) (hY : 0 < Y) (hScale : 2 * Real.sinh (T / 2) ≤ Y)
    (hf : ∀ u > T, f u = 0) (k : ℤ) (hk : k ≠ 0) (z : ℍ) (hz : z.im < Y⁻¹) :
    radialKernel f (2*Real.arsinh (|(k:ℝ)|/(2*z.im))) = 0 := by
  apply radialKernel_zero_outside f T hf
  have hk' : (1:ℝ) ≤ |(k:ℝ)| := by
    exact_mod_cast (Int.one_le_abs hk)
  have hIm : Y*z.im < 1 := by
    have h := mul_lt_mul_of_pos_left hz hY
    rwa [mul_inv_cancel₀ hY.ne'] at h
  have hS : (2*Real.sinh (T/2))*z.im ≤ |(k:ℝ)| :=
    (mul_le_mul_of_nonneg_right hScale z.im_pos.le).trans (hIm.le.trans hk')
  have hR : Real.sinh (T/2) ≤ |(k:ℝ)|/(2*z.im) :=
    (le_div_iff₀ (by have := z.im_pos; positivity)).mpr (by linarith only [hS])
  have hI := Real.arsinh_le_arsinh.mpr hR
  rw [Real.arsinh_sinh] at hI
  linarith only [hI]

/-- For a width-one cusp translation, the lifted true truncation indicator
can be deleted on the full strip below the cutoff. -/
theorem source_parabolic_kernel_full_strip (f : ℝ → ℝ)
    (T Y : ℝ) (hY : 0 < Y) (hScale : 2 * Real.sinh (T / 2) ≤ Y)
    (hf : ∀ u > T, f u = 0) (i : Fin C.atlas.count) (k : ℤ) (hk : k ≠ 0)
    (z : ℍ) (hz : z.im ≤ Y) :
    (((⋃ j : Fin C.atlas.count, OrbitSurface.projection C.lift.group ''
        ((fun w : ℍ => C.atlas.scaling j • w) '' {w : ℍ | Y < w.im}))ᶜ).indicator
      (fun _ => radialKernel f (2*Real.arsinh (|(k:ℝ)|/(2*z.im)))))
      (OrbitSurface.projection C.lift.group (C.atlas.scaling i • z)) =
        radialKernel f (2*Real.arsinh (|(k:ℝ)|/(2*z.im))) := by
  by_cases h : Y⁻¹ ≤ z.im
  · exact indicator_of_mem (source_cusp_middle_band_retained C Y hY i z h hz) _
  · rw [parabolic_translation_radial_kernel_zero_below f T Y hY hScale hf k hk z (lt_of_not_ge h)]
    simp [Set.indicator]

end WP.V5.AmbientSpectral
