import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

noncomputable section
open Metric Set

namespace WP.Topology.PlanarPolarCylinder

abbrev UnitSphere := sphere (0 : ℂ) 1
abbrev PuncturedDisk := {z : ℂ // ‖z‖ ≤ 1 ∧ z ≠ 0}

def radialDisk : (UnitSphere × Ioc (0 : ℝ) 1) ≃ₜ PuncturedDisk where
  toFun p := ⟨p.2.val • p.1.val, by
    have hz : ‖p.1.val‖ = 1 := by simpa using p.1.property
    constructor
    · simpa [norm_smul, Real.norm_of_nonneg p.2.property.1.le, hz] using p.2.property.2
    · exact smul_ne_zero p.2.property.1.ne' (norm_ne_zero_iff.mp (by rw [hz]; norm_num))⟩
  invFun z :=
    (⟨‖z.val‖⁻¹ • z.val, by
      have hn : ‖z.val‖ ≠ 0 := norm_ne_zero_iff.mpr z.property.2
      simp [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hn]⟩,
     ⟨‖z.val‖, norm_pos_iff.mpr z.property.2, z.property.1⟩)
  left_inv p := by
    rcases p with ⟨⟨z,hz⟩,⟨r,hr⟩⟩
    have hzn : ‖z‖ = 1 := by simpa using hz
    have hr0 : r ≠ 0 := hr.1.ne'
    apply Prod.ext
    · apply Subtype.ext
      simp [norm_smul, Real.norm_of_nonneg hr.1.le, hzn, smul_smul, hr0]
    · apply Subtype.ext
      simp [norm_smul, Real.norm_of_nonneg hr.1.le, hzn]
  right_inv z := by
    apply Subtype.ext
    simp [smul_smul, norm_ne_zero_iff.mpr z.property.2]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((continuous_norm.comp continuous_subtype_val).inv₀
        (fun z => norm_ne_zero_iff.mpr z.property.2)).smul continuous_subtype_val
    · fun_prop

def cylinderRadius : Ici (0 : ℝ) ≃ₜ Ioc (0 : ℝ) 1 where
  toFun t := ⟨1 / (1 + t.val), by
    have ht : 0 < 1 + t.val := by linarith [show 0 ≤ t.val from t.property]
    constructor
    · positivity
    · apply (div_le_one ht).mpr
      linarith [show 0 ≤ t.val from t.property]⟩
  invFun r := ⟨1 / r.val - 1, by
    change 0 ≤ 1 / r.val - 1
    apply sub_nonneg.mpr
    exact (le_div_iff₀ r.property.1).mpr (by simpa using r.property.2)⟩
  left_inv t := by
    apply Subtype.ext
    have ht : 1 + t.val ≠ 0 := by linarith [show 0 ≤ t.val from t.property]
    dsimp
    field_simp
    ring
  right_inv r := by
    apply Subtype.ext
    have hr : r.val ≠ 0 := r.property.1.ne'
    dsimp
    field_simp
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.div (continuous_const.add continuous_subtype_val)
      (fun t => by linarith [show 0 ≤ t.val from t.property])
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.div continuous_subtype_val (fun r => r.property.1.ne')).sub
      continuous_const

def polarCylinder : (UnitSphere × Ici (0 : ℝ)) ≃ₜ PuncturedDisk :=
  ((Homeomorph.refl UnitSphere).prodCongr cylinderRadius).trans radialDisk

@[simp] theorem polarCylinder_coe (z : UnitSphere) (t : Ici (0 : ℝ)) :
    (polarCylinder (z, t)).val = (1 / (1 + t.val)) • z.val := rfl

@[simp] theorem polarCylinder_boundary (z : UnitSphere) :
    (polarCylinder (z, ⟨0, by simp⟩)).val = z.val := by
  simp

theorem polarCylinder_interior_iff (z : UnitSphere) (t : Ici (0 : ℝ)) :
    ‖(polarCylinder (z, t)).val‖ < 1 ↔ 0 < t.val := by
  have hz : ‖z.val‖ = 1 := by simpa using z.property
  have ht : 0 < 1 + t.val := by linarith [show 0 ≤ t.val from t.property]
  rw [polarCylinder_coe, norm_smul, Real.norm_of_nonneg (by positivity), hz, mul_one]
  rw [div_lt_one ht]
  constructor <;> intro h <;> linarith

end WP.Topology.PlanarPolarCylinder
