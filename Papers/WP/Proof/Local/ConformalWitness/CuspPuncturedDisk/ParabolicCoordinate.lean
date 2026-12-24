import Papers.WP.Proof.Local.ConformalWitness.CuspPuncturedDisk.Exponential
import Papers.WP.Proof.Geometry.ParabolicCylinder

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- The actual exponential coordinate in the given SL frame. The positive
period is deliberate: negative signed parabolic translation stays holomorphic. -/
def upstairsCuspQ (P : SL(2, ℝ)) (q : ℝ) (z : ℍ) : ℂ :=
  Function.Periodic.qParam |q| (P⁻¹ • z : ℍ)

theorem int_multiple_abs_iff (q a : ℝ) :
    (∃ m : ℤ, a = (m : ℝ) * q) ↔ ∃ m : ℤ, a = (m : ℝ) * |q| := by
  by_cases hq : 0 ≤ q
  · rw [abs_of_nonneg hq]
  · rw [abs_of_neg (lt_of_not_ge hq)]
    constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨-m, ?_⟩ <;> push_cast <;> nlinarith

/-- WHOLE fibres of the analytic coordinate equal the existing actual
cylinder fibres, including every translate and both signs of q. -/
theorem upstairsCuspQ_eq_iff_cylinder (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (z w : ℍ) : upstairsCuspQ P q z = upstairsCuspQ P q w ↔
      parabolicCylinderMap P q z = parabolicCylinderMap P q w := by
  let z' : ℍ := P⁻¹ • z
  let w' : ℍ := P⁻¹ • w
  change Function.Periodic.qParam |q| (z' : ℂ) =
    Function.Periodic.qParam |q| (w' : ℂ) ↔ _
  rw [qParam_eq_iff_int_period |q| (abs_ne_zero.mpr hq)]
  constructor
  · rintro ⟨m, hm⟩
    have hx : w'.re = z'.re + (m : ℝ) * |q| := by
      simpa using congrArg Complex.re hm
    have hy : w'.im = z'.im := by simpa using congrArg Complex.im hm
    have ht : ∃ n : ℤ, w'.re - z'.re = (n : ℝ) * q :=
      (int_multiple_abs_iff q _).mpr ⟨m, by linarith⟩
    obtain ⟨n, hn⟩ := ht
    apply Prod.ext
    · apply Eq.symm
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      apply AddSubgroup.mem_zmultiples_iff.mpr
      refine ⟨n, ?_⟩
      change n • q = w'.re - z'.re
      simpa only [zsmul_eq_mul] using hn.symm
    · change Real.log z'.im = Real.log w'.im
      rw [hy]
  · intro he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    have ht := QuotientAddGroup.eq_iff_sub_mem.mp hx.symm
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
    have hr : w'.re - z'.re = (n : ℝ) * q := by
      change n • q = w'.re - z'.re at hn
      simpa only [zsmul_eq_mul] using hn.symm
    obtain ⟨m, hm⟩ := (int_multiple_abs_iff q _).mp ⟨n, hr⟩
    refine ⟨m, ?_⟩
    apply Complex.ext
    · change w'.re = _
      simpa using (show w'.re = z'.re + (m : ℝ) * |q| by linarith)
    · have hlog : Real.log z'.im = Real.log w'.im := hy
      have him : z'.im = w'.im :=
        Real.log_injOn_pos z'.im_pos w'.im_pos hlog
      simpa using him.symm

theorem upstairsCuspQ_eq_iff_projection (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (z w : ℍ) :
    upstairsCuspQ P q z = upstairsCuspQ P q w ↔
      OrbitSurface.projection (Subgroup.zpowers A) z =
        OrbitSurface.projection (Subgroup.zpowers A) w := by
  rw [upstairsCuspQ_eq_iff_cylinder P q hq,
    parabolicCylinderMap_eq_iff_projection P A q hform]

/-- The target is the actual open punctured complex disk. -/
abbrev PuncturedDisk (r : ℝ) := {w : ℂ // w ≠ 0 ∧ ‖w‖ < r}

theorem upstairsCuspQ_mem_disk (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0) (z : ℍ) :
    upstairsCuspQ P q z ≠ 0 ∧ ‖upstairsCuspQ P q z‖ < 1 := by
  refine ⟨Function.Periodic.qParam_ne_zero _, ?_⟩
  have h := (Function.Periodic.norm_qParam_lt_iff (abs_pos.mpr hq) 0
    (P⁻¹ • z : ℍ)).mpr (P⁻¹ • z : ℍ).im_pos
  simpa [upstairsCuspQ] using h

def upstairsDisk (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0) (z : ℍ) : PuncturedDisk 1 :=
  ⟨upstairsCuspQ P q z, upstairsCuspQ_mem_disk P q hq z⟩

theorem upstairsDisk_isOpenQuotientMap (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0) :
    IsOpenQuotientMap (upstairsDisk P q hq) := by
  have hc : Continuous (upstairsCuspQ P q) :=
    Function.Periodic.continuous_qParam.comp
      (UpperHalfPlane.continuous_coe.comp (Homeomorph.smul P⁻¹).continuous)
  have ho : IsOpenMap (upstairsCuspQ P q) :=
    (isOpenMap_qParam |q| (abs_ne_zero.mpr hq)).comp
      (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.comp (Homeomorph.smul P⁻¹).isOpenMap)
  have hopen : IsOpen {w : ℂ | w ≠ 0 ∧ ‖w‖ < (1 : ℝ)} :=
    isOpen_ne.inter
      (isOpen_lt continuous_norm continuous_const)
  refine ⟨?_, hc.subtype_mk _, (hopen.isOpenEmbedding_subtypeVal.isOpenMap_iff).mpr ho⟩
  intro w
  let v : ℍ := ⟨Function.Periodic.invQParam |q| w.val,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (abs_pos.mpr hq)
      w.property.2 w.property.1⟩
  refine ⟨P • v, Subtype.ext ?_⟩
  change Function.Periodic.qParam |q| (P⁻¹ • (P • v) : ℍ) = w.val
  rw [inv_smul_smul]
  exact Function.Periodic.qParam_right_inv (abs_ne_zero.mpr hq) w.property.1

/-- Descend to the EXISTING original orbit quotient. No alternate setoid,
surface carrier, or quotient topology is introduced. -/
def parabolicDisk (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) : OrbitSurface (Subgroup.zpowers A) → PuncturedDisk 1 :=
  Quotient.lift (upstairsDisk P q hq) fun z w h => Subtype.ext
    ((upstairsCuspQ_eq_iff_projection P A q hform hq z w).mpr (Quotient.sound h))

@[simp] theorem parabolicDisk_projection (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (z : ℍ) :
    parabolicDisk P A q hform hq (OrbitSurface.projection (Subgroup.zpowers A) z) =
      upstairsDisk P q hq z := rfl

def parabolicDiskHomeomorph (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) : OrbitSurface (Subgroup.zpowers A) ≃ₜ PuncturedDisk 1 :=
  (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨
    (OrbitSurface.isOpenQuotientMap_projection (Subgroup.zpowers A)).isQuotientMap.of_comp_isQuotientMap (g := parabolicDisk P A q hform hq)
        (upstairsDisk_isOpenQuotientMap P q hq).isQuotientMap,
    by
      intro x y he
      obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective _ x
      obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective _ y
      exact (upstairsCuspQ_eq_iff_projection P A q hform hq z w).mp
        (congrArg Subtype.val he)⟩).homeomorph (parabolicDisk P A q hform hq)

@[simp] theorem parabolicDiskHomeomorph_projection (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (z : ℍ) :
    (parabolicDiskHomeomorph P A q hform hq
      (OrbitSurface.projection (Subgroup.zpowers A) z)).val = upstairsCuspQ P q z := rfl

end WP.V5.Local.ConformalWitness.CuspPuncturedDisk
