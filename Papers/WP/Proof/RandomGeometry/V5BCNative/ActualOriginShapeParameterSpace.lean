import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRelativeFaceReadouts
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginIntrinsicShapeCode

/-! The actual parameter vector contains the original relative positive
contact angles and retained period positions, with one anchor per face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane BigOperators
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "P" => S.atlas.scaling (S.labels i)

/-- The literal original positive contacts of a chosen quotient face. -/
abbrev ActualOriginPositiveShapeContact (e : ActualOriginPositiveCenter S i) :=
  ↥(actualOriginNearestPoles Γ P (actualOriginPositiveCenterLift S i e))

/-- The true retained finite contacts in the original fixed period. -/
abbrev ActualOriginPeriodShapeContact (j : {j : Fin n // j ≠ i}) :=
  ↥(actualOriginNullContactAbscissas Γ P (S.atlas.scaling (S.labels j))
    (actualOriginRetainedSupportCoefficient S i j) ∩ Ico (0 : ℝ) 1)

/-- The actual origin-nearest selected fan corner supplies the omitted positive angle. -/
def actualOriginPositiveShapeAnchor (e : ActualOriginPositiveCenter S i) :
    ActualOriginPositiveShapeContact S i e :=
  ⟨kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (actualOriginPositiveAnchor S i e)) Complex.I,
    actual_origin_positive_anchor_mem S i e⟩

/-- An original nonempty retained period supplies the omitted relative width coordinate. -/
def actualOriginPeriodShapeAnchor (j : {j : Fin n // j ≠ i}) :
    ActualOriginPeriodShapeContact S i j := by
  have h := actual_origin_retained_period_valence_ge_one S i j
  have hCard : 0 < Nat.card (ActualOriginPeriodShapeContact S i j) := h
  exact Classical.choice (Nat.card_pos_iff.mp hCard).1

/-- The original positive and null contact list with precisely one anchor
omitted per actual face. -/
abbrev ActualOriginShapeParameterIndex :=
  (Σ e : ActualOriginPositiveCenter S i,
    {u : ActualOriginPositiveShapeContact S i e // u ≠ actualOriginPositiveShapeAnchor S i e}) ⊕
  Σ j : {j : Fin n // j ≠ i},
    {u : ActualOriginPeriodShapeContact S i j // u ≠ actualOriginPeriodShapeAnchor S i j}

private theorem actual_origin_positive_contact_finite (e : ActualOriginPositiveCenter S i) :
    Finite (ActualOriginPositiveShapeContact S i e) := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  exact ((actual_origin_nearest_poles_finite Γ P p hp hP _).1.subset (by
    rintro u ⟨g,he,hg⟩
    exact ⟨g,he.symm,hg⟩)).to_subtype

private theorem actual_origin_period_contact_finite (j : {j : Fin n // j ≠ i}) :
    Finite (ActualOriginPeriodShapeContact S i j) := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  let Q := S.atlas.scaling (S.labels j)
  let r := actualOriginRetainedSupportCoefficient S i j
  exact ((actual_origin_null_contact_abscissas_finite_on_interval Γ P Q p
    (atlas_generator_primitive Γ S.atlas (S.labels i))
    (atlas_generator_signed_frame Γ S.atlas (S.labels i)) r
    (actual_origin_retained_support_coefficient_spec S i j).1 0 1).subset
       (Set.inter_subset_inter_right _ Ico_subset_Icc_self)).to_subtype

/-- There are finitely many actual relative angle and width coordinates. -/
theorem actual_origin_shape_parameter_index_finite :
    Finite (ActualOriginShapeParameterIndex S i) := by
  let _ : Finite (ActualOriginPositiveCenter S i) :=
    (actual_labelled_three_nearest_quotient_finite S i).to_subtype
  let _ := actual_origin_positive_contact_finite S i
  let _ := actual_origin_period_contact_finite S i
  infer_instance

private theorem actual_origin_contact_card_remove_anchor {α : Type*} [Finite α] (a : α) :
    Nat.card {b : α // b ≠ a} = Nat.card α-1 := by
  classical
  have he := Nat.card_congr (Equiv.optionSubtypeNe a)
  rw [Finite.card_option] at he
  omega

/-- The actual original coordinate vector has exactly the parameter count
used by the strict degeneration dimension estimate. -/
theorem actual_origin_shape_parameter_index_card
    [Fintype (ActualOriginPositiveCenter S i)] [Fintype {j : Fin n // j ≠ i}] :
    Nat.card (ActualOriginShapeParameterIndex S i) =
      (∑ e : ActualOriginPositiveCenter S i, (actualOriginPositiveFaceValence S i e - 1)) +
      ∑ j : {j : Fin n // j ≠ i}, (actualOriginRetainedPeriodValence S i j - 1) := by
  let _ := actual_origin_positive_contact_finite S i
  let _ := actual_origin_period_contact_finite S i
  unfold ActualOriginShapeParameterIndex
  rw [Nat.card_sum,Nat.card_sigma,Nat.card_sigma]
  simp only [actual_origin_contact_card_remove_anchor]
  rfl

/-- The true normalized angle of a positive contact in the frame of its actual center. -/
def actualOriginPositiveShapeAngle (e : ActualOriginPositiveCenter S i)
    (u : ActualOriginPositiveShapeContact S i e) : ℝ :=
  Complex.arg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
    (actualOriginPositiveCenterLift S i e).toSL2R⁻¹) u)

/-- The actual full real vector in its intrinsic finite index set. -/
def actualOriginShapeParameterValue : ActualOriginShapeParameterIndex S i → ℝ
  | .inl ⟨e,u⟩ => actualOriginPositiveShapeAngle S i e u.val -
      actualOriginPositiveShapeAngle S i e (actualOriginPositiveShapeAnchor S i e)
  | .inr ⟨j,u⟩ => u.val.val - (actualOriginPeriodShapeAnchor S i j).val

/-- Reading a positive corner gives either the omitted anchor or its literal index. -/
def actualOriginPositiveShapeIndex (e : ActualOriginPositiveCenter S i)
    (u : ActualOriginPositiveShapeContact S i e) : Option (ActualOriginShapeParameterIndex S i) := by
  classical
  exact if h : u = actualOriginPositiveShapeAnchor S i e then none else some (.inl ⟨e,u,h⟩)

/-- Reading a retained period contact gives the original omitted anchor or its literal index. -/
def actualOriginPeriodShapeIndex (j : {j : Fin n // j ≠ i})
    (u : ActualOriginPeriodShapeContact S i j) : Option (ActualOriginShapeParameterIndex S i) := by
  classical
  exact if h : u = actualOriginPeriodShapeAnchor S i j then none
    else some (.inr ⟨j,u,h⟩)

/-- The relative positive angle is read from exactly its original vector position. -/
theorem actual_origin_positive_shape_index_readout (e : ActualOriginPositiveCenter S i)
    (u : ActualOriginPositiveShapeContact S i e) :
    (actualOriginPositiveShapeIndex S i e u).elim 0 (actualOriginShapeParameterValue S i) =
      actualOriginPositiveShapeAngle S i e u -
        actualOriginPositiveShapeAngle S i e (actualOriginPositiveShapeAnchor S i e) := by
  unfold actualOriginPositiveShapeIndex
  split_ifs with he
  · rw [he,sub_self]
    rfl
  · rfl

/-- The relative retained period position is read from its actual vector position. -/
theorem actual_origin_period_shape_index_readout (j : {j : Fin n // j ≠ i})
    (u : ActualOriginPeriodShapeContact S i j) :
    (actualOriginPeriodShapeIndex S i j u).elim 0 (actualOriginShapeParameterValue S i) =
      u.val - (actualOriginPeriodShapeAnchor S i j).val := by
  unfold actualOriginPeriodShapeIndex
  split_ifs with he
  · rw [he,sub_self]
    rfl
  · rfl

end WP.V5.Brownian.BC
