import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Papers.WP.Proof.Geometry.UnitCuspGeometry

/-! The full width-one period is a genuine fundamental domain for the
actual cusp cyclic subgroup on the original upper half-plane area. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic

open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups

variable {Γ : Subgroup SL(2, ℝ)}

theorem cusp_full_period_fundamentalDomain (P : SL(2, ℝ)) (γ : Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    IsFundamentalDomain (Subgroup.zpowers γ)
      ((fun z : ℍ => P • z) '' {z : ℍ | z.re ∈ Ico 0 1}) volume := by
  let S := {z : ℍ | z.re ∈ Ico 0 1}
  let D := (fun z : ℍ => P • z) '' S
  have hS : MeasurableSet S := measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable
  have hD : MeasurableSet D := (Homeomorph.smul P).measurableEmbedding.measurableSet_image.mpr hS
  refine IsFundamentalDomain.mk' hD.nullMeasurableSet fun z => ?_
  let w := P⁻¹ • z
  have hZ : P • w = z := by simp [w]
  have hMem (k : ℤ) : (γ^k : Γ) • z ∈ D ↔ w.re + (k:ℝ) ∈ Ico 0 1 := by
    change (((γ^k : Γ):SL(2, ℝ)) • z) ∈ D ↔ _
    rw [← hZ,Subgroup.coe_zpow,framed_parabolic_zpow P γ 1 hForm,mul_one]
    have he := (isometry_smul ℍ P).injective
    change P • ((k:ℝ) +ᵥ w) ∈ (fun z : ℍ => P • z) '' S ↔ _
    rw [he.mem_set_image]
    change ((k:ℝ) +ᵥ w).re ∈ Ico 0 1 ↔ _
    rw [UpperHalfPlane.vadd_re,add_comm]
  obtain ⟨k,hk⟩ := exists_integer_horizontal_reduce 1 w.re (by norm_num)
  have hk' : w.re + (k:ℝ) ∈ Ico 0 1 := by simpa only [mul_one, abs_one] using hk
  refine ⟨⟨γ^k,⟨k,rfl⟩⟩,(hMem k).mpr hk',?_⟩
  rintro ⟨a,m,rfl⟩ hm
  have hm' := (hMem m).mp hm
  have hShift : (w.re + (k:ℝ)) + ((m-k:ℤ):ℝ)*1 ∈ Ico 0 |(1:ℝ)| := by
    simpa only [mul_one,abs_one,Int.cast_sub,add_sub_cancel_right,
      show w.re+(k:ℝ)+((m:ℝ)-(k:ℝ)) = w.re+(m:ℝ) by ring] using hm'
  have hEq := integer_horizontal_reduce_unique (1:ℝ) (w.re + (k:ℝ)) (by norm_num)
    (m-k) (by simpa only [abs_one] using hk') hShift
  have hmk : m = k := sub_eq_zero.mp hEq
  subst m
  rfl

end WP.V5.Spectral.ActualTraceDeterministic
