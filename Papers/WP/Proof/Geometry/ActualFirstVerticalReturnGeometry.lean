import Papers.WP.Proof.Geometry.ActualRecurrentVerticalRays
import Papers.WP.Proof.Geometry.UnitCuspGeometry

/-! A simple initial arc up to a genuine first double point.
The actual unit cusp height bound gives a compact vertical window, even
though the geodesic starts at infinite height. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open MeasureTheory Set HyperbolicModel HyperbolicCusps HyperbolicMargulis
open HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2, ℝ))

/-- The endpoint of a return is the lower of two distinct heights. -/
def verticalReturn (x : ℝ) (z : ℍ) : Prop :=
  z.re = x ∧ ∃ a : Γ, (a • z).re = x ∧ z.im < (a • z).im

theorem has_verticalReturn_iff (x : ℝ) :
    (∃ z : ℍ, verticalReturn Γ x z) ↔ ¬verticalInjective Γ x := by
  constructor
  · rintro ⟨z, hz, a, ha, hi⟩ hinj
    exact hi.ne (congrArg UpperHalfPlane.im (hinj a a.property z hz ha).symm)
  · intro h
    unfold verticalInjective at h
    push Not at h
    obtain ⟨g, hg, z, hz, hgx, hne⟩ := h
    have hn : (g • z).im ≠ z.im :=
      fun he => hne (UpperHalfPlane.ext_re_im (hgx.trans hz.symm) he)
    rcases hn.lt_or_gt with he | he
    · refine ⟨g • z, hgx, ⟨g⁻¹, Γ.inv_mem hg⟩, ?_, ?_⟩
      · change (g⁻¹ • g • z).re = x
        rwa [inv_smul_smul]
      · change (g • z).im < (g⁻¹ • g • z).im
        rwa [inv_smul_smul]
    · exact ⟨z, hz, ⟨g, hg⟩, hgx, he⟩

/-- At the greatest lower return height the projection is injective on
the whole strict upper ray, not only on a compact subinterval. -/
def firstVerticalReturn (x : ℝ) (z : ℍ) : Prop :=
  verticalReturn Γ x z ∧ ∀ w, verticalReturn Γ x w → w.im ≤ z.im

private theorem compact_vertical_window (x r R : ℝ) (hr : 0 < r) :
    IsCompact {z : ℍ | z.re = x ∧ r ≤ z.im ∧ z.im ≤ R} := by
  let f (t : Icc r R) := verticalPoint x t.val (hr.trans_le t.property.1)
  have hc : Continuous f := by
    apply continuous_induced_rng.mpr
    have he (t : Icc r R) : (f t : ℂ) = x + (t.val : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [f, verticalPoint]
    simp only [Function.comp_def, he]
    fun_prop
  have he : range f = {z : ℍ | z.re = x ∧ r ≤ z.im ∧ z.im ≤ R} := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, t.property⟩
    · rintro ⟨hz, hi⟩
      exact ⟨⟨z.im, hi⟩, UpperHalfPlane.ext_re_im hz.symm rfl⟩
  rw [← he]
  exact isCompact_range hc

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem first_of_height_bound (x : ℝ)
    (h : ¬verticalInjective Γ x)
    (hbound : ∀ (z : ℍ) (a : Γ), z.re = x → (a • z).re = x → z.im < (a • z).im →
       (a • z).im ≤ z.im⁻¹) :
    ∃ z : ℍ, firstVerticalReturn Γ x z := by
  classical
  obtain ⟨z₀, h₀⟩ := (has_verticalReturn_iff Γ x).mpr h
  let K := {z : ℍ | z.re = x ∧ z₀.im ≤ z.im ∧ z.im ≤ z₀.im⁻¹}
  have hK : IsCompact K := compact_vertical_window _ _ _ z₀.im_pos
  let B := {a : Γ | ((a • ·) '' K ∩ K).Nonempty ∧ a ≠ 1}
  have hB : B.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK hK).subset
      fun _ h => h.1
  let D (a : Γ) := K ∩ ((a • ·) ⁻¹' K ∩ {z : ℍ | z.im ≤ (a • z).im})
  let U := ⋃ a ∈ B, D a
  have hU : IsCompact U := by
    refine hB.isCompact_biUnion fun a _ => hK.inter_right ?_
    exact (hK.isClosed.preimage (continuous_const_smul a)).inter
      (isClosed_le UpperHalfPlane.continuous_im
        (UpperHalfPlane.continuous_im.comp (continuous_const_smul a)))
  have hr (z : ℍ) (hz : verticalReturn Γ x z) (hi : z₀.im ≤ z.im) : z ∈ U := by
    obtain ⟨hx, a, ha, hlt⟩ := hz
    have hup := (hbound z a hx ha hlt).trans (inv_anti₀ z₀.im_pos hi)
    have hzK : z ∈ K := ⟨hx, hi, hlt.le.trans hup⟩
    have haK : a • z ∈ K := ⟨ha, hi.trans hlt.le, hup⟩
    have hne : a ≠ 1 := fun he => hlt.ne (by rw [he, one_smul])
    exact mem_iUnion₂.mpr ⟨a, ⟨⟨a • z, ⟨z, hzK, rfl⟩, haK⟩, hne⟩, hzK, haK, hlt.le⟩
  have hz₀ := hr z₀ h₀ le_rfl
  obtain ⟨z, hz, hm⟩ := hU.exists_isMaxOn ⟨z₀, hz₀⟩ UpperHalfPlane.continuous_im.continuousOn
  refine ⟨z, ?_, ?_⟩
  · obtain ⟨a, ha, hzK, haK, hle⟩ := mem_iUnion₂.mp hz
    refine ⟨hzK.1, a, haK.1, lt_of_le_of_ne hle ?_⟩
    intro he
    apply ha.2
    exact IsCancelSMul.eq_one_of_smul (show a • z = z from
      UpperHalfPlane.ext_re_im (haK.1.trans hzK.1.symm) he.symm)
  · intro w hw
    rcases le_total z₀.im w.im with hl | hl
    · exact hm (hr w hw hl)
    · exact hl.trans (hm hz₀)

theorem unitCusp_shift_bound (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hu : inFrame 1 γ = unipotent 1 ∨ inFrame 1 γ = -unipotent 1)
    (z : ℍ) (a : Γ) (hi : (a • z).im ≠ z.im) :
    (a • z).im ≤ z.im⁻¹ ∧ (a : SL(2, ℝ)) 1 0 ≠ 0 := by
  have h : a ∉ Subgroup.zpowers γ := by
    intro h'
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp h'
    have he := framed_parabolic_zpow 1 γ 1 hu n z
    simp only [one_smul] at he
    apply hi
    change (((γ ^ n : Γ) : SL(2, ℝ)) • z).im = z.im
    rw [Subgroup.coe_zpow, he, UpperHalfPlane.vadd_im]
  constructor
  · change ((a : SL(2, ℝ)) • z).im ≤ z.im⁻¹
    simpa only [inFrame, inv_one, one_mul, mul_one] using
      actual_unit_cusp_other_translate_height Γ 1 γ a hγ hu h z
  · intro hc
    obtain ⟨n, hn⟩ := upper_in_frame_is_power Γ 1 γ a hγ hu
      (by simpa only [inFrame, inv_one, one_mul, mul_one] using hc)
    exact h (Subgroup.mem_zpowers_iff.mpr ⟨n, hn.symm⟩)

/-- The exact normalized primitive unit cusp at infinity bounds every
nontrivial return by the inverse of the lower height. -/
theorem unitCusp_firstVerticalReturn (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hu : inFrame 1 γ = unipotent 1 ∨ inFrame 1 γ = -unipotent 1)
    {x : ℝ} (hx : ¬verticalInjective Γ x) :
    ∃ z : ℍ, firstVerticalReturn Γ x z := by
  exact first_of_height_bound Γ x hx fun z a _ _ hi =>
    (unitCusp_shift_bound Γ γ hγ hu z a hi.ne').1

end WP.Geometry.HyperbolicGaps
