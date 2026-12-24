import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

noncomputable section
open Metric Set

namespace WP.Topology.PlanarClosedAnnulus

abbrev UnitSphere := sphere (0 : ℂ) 1
abbrev ClosedAnnulus (a b : ℝ) := {z : ℂ // a ≤ ‖z‖ ∧ ‖z‖ ≤ b}

def radialAnnulus (a b : ℝ) (ha : 0 < a) :
    (UnitSphere × Icc a b) ≃ₜ ClosedAnnulus a b where
  toFun p := ⟨p.2.val • p.1.val, by
    have hz : ‖p.1.val‖ = 1 := by simpa using p.1.property
    have hr : 0 ≤ p.2.val := ha.le.trans p.2.property.1
    simpa only [norm_smul, Real.norm_of_nonneg hr, hz, mul_one] using
      (show a ≤ p.2.val ∧ p.2.val ≤ b from p.2.property)⟩
  invFun z :=
    (⟨‖z.val‖⁻¹ • z.val, by
      have hn : ‖z.val‖ ≠ 0 := ne_of_gt (ha.trans_le z.property.1)
      simp [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hn]⟩,
     ⟨‖z.val‖, z.property⟩)
  left_inv p := by
    have hz : ‖p.1.val‖ = 1 := by simpa using p.1.property
    have hr : 0 < p.2.val := ha.trans_le p.2.property.1
    apply Prod.ext
    · apply Subtype.ext
      simp [norm_smul, Real.norm_of_nonneg hr.le, hz, smul_smul, hr.ne']
    · apply Subtype.ext
      simp [norm_smul, Real.norm_of_nonneg hr.le, hz]
  right_inv z := by
    have hn : ‖z.val‖ ≠ 0 := ne_of_gt (ha.trans_le z.property.1)
    apply Subtype.ext
    simp [smul_smul, hn]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((continuous_norm.comp continuous_subtype_val).inv₀
        (fun z => ne_of_gt (ha.trans_le z.property.1))).smul continuous_subtype_val
    · fun_prop

def closedAnnulus (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (UnitSphere × unitInterval) ≃ₜ ClosedAnnulus a b :=
  ((Homeomorph.refl UnitSphere).prodCongr (iccHomeoI a b hab).symm).trans
    (radialAnnulus a b ha)

@[simp] theorem closedAnnulus_coe (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (z : UnitSphere) (t : unitInterval) :
    (closedAnnulus a b ha hab (z,t)).val = ((b - a) * t.val + a) • z.val := by
  change ((iccHomeoI a b hab).symm t).val • z.val = _
  rw [iccHomeoI_symm_apply_coe]

@[simp] theorem closedAnnulus_zero (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (z : UnitSphere) :
    (closedAnnulus a b ha hab (z, 0)).val = a • z.val := by simp

@[simp] theorem closedAnnulus_one (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (z : UnitSphere) :
    (closedAnnulus a b ha hab (z, 1)).val = b • z.val := by simp

theorem closedAnnulus_range (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Set.range (fun p => (closedAnnulus a b ha hab p).val) =
      closedBall (0 : ℂ) b \ ball 0 a := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using
      (closedAnnulus a b ha hab p).property.2,
      by simpa only [mem_ball, dist_zero_right, not_lt] using
        (closedAnnulus a b ha hab p).property.1⟩
  · intro hz
    have hz' : a ≤ ‖z‖ ∧ ‖z‖ ≤ b := by
      simpa only [mem_diff, mem_closedBall, mem_ball, dist_zero_right,
        not_lt, and_comm] using hz
    obtain ⟨p,hp⟩ := (closedAnnulus a b ha hab).surjective ⟨z,hz'⟩
    exact ⟨p, congrArg (fun x : ClosedAnnulus a b => x.val) hp⟩

end WP.Topology.PlanarClosedAnnulus
