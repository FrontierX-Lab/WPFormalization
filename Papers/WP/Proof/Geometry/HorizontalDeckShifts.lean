import Papers.WP.Proof.Geometry.HyperbolicPrimitivePeriod

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.Axial.AxisClassification

/-- Actual horizontal translations supplied by the given original deck group.
This records the action on all of ℍ, not a hypothetical cusp chart. -/
def horizontalShifts (Γ : Subgroup SL(2, ℝ)) : AddSubgroup ℝ where
  carrier := {q | ∃ γ : Γ, ∀ z : ℍ, (γ : SL(2, ℝ)) • z = q +ᵥ z}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro x y ⟨γ,hγ⟩ ⟨δ,hδ⟩
    refine ⟨γ * δ, fun z => ?_⟩
    change ((γ : SL(2, ℝ)) * (δ : SL(2, ℝ))) • z = _
    rw [mul_smul, hδ, hγ, add_vadd]
  neg_mem' := by
    rintro q ⟨γ,hγ⟩
    refine ⟨γ⁻¹, fun z => ?_⟩
    apply (isometry_smul ℍ (γ : SL(2, ℝ))).injective
    change (γ : SL(2, ℝ)) • ((γ : SL(2, ℝ))⁻¹ • z) = _
    dsimp only
    rw [smul_inv_smul, hγ, ← add_vadd]
    simp

variable (Γ : Subgroup SL(2, ℝ))

/-- The period is an actual period of the original quotient projection,
at every height and every point of ℍ. -/
theorem projection_horizontal_period {q : ℝ} (hq : q ∈ horizontalShifts Γ) (z : ℍ) :
    OrbitSurface.projection Γ (q +ᵥ z) = OrbitSurface.projection Γ z := by
  obtain ⟨γ,hγ⟩ := hq
  rw [← hγ]
  exact OrbitSurface.projection_smul Γ γ z

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- No nonzero sufficiently small horizontal deck shift exists. The proof
uses the actual quotient local isometry and the genuine unipotent displacement
bound; the horizontal horocycle is not treated as a geodesic isometry ℝ → ℍ. -/
theorem horizontalShifts_isolated_zero :
    ∃ r > 0, Disjoint (horizontalShifts Γ : Set ℝ) (Ioo 0 r) := by
  obtain ⟨r,hr,hi⟩ := OrbitSurface.exists_ball_projection_isometry Γ UpperHalfPlane.I
  refine ⟨r,hr,Set.disjoint_left.mpr ?_⟩
  intro q hq hqr
  have hzero : UpperHalfPlane.I ∈ Metric.ball UpperHalfPlane.I r := by simpa using hr
  have hball : q +ᵥ UpperHalfPlane.I ∈ Metric.ball UpperHalfPlane.I r := by
    have h := unipotent_displacement_le q UpperHalfPlane.I
    rw [unipotent_smul] at h
    simp only [UpperHalfPlane.I_im, div_one, abs_of_pos hqr.1] at h
    change dist (q +ᵥ UpperHalfPlane.I) UpperHalfPlane.I < r
    rw [dist_comm]
    exact h.trans_lt hqr.2
  have he := congrArg Subtype.val (hi.injective
    (show OrbitSurface.projection Γ
        (⟨q +ᵥ UpperHalfPlane.I,hball⟩ : Metric.ball UpperHalfPlane.I r) =
      OrbitSurface.projection Γ (⟨UpperHalfPlane.I,hzero⟩ : Metric.ball UpperHalfPlane.I r) from
        projection_horizontal_period Γ hq UpperHalfPlane.I))
  have hqzero : q = 0 := (UpperHalfPlane.vadd_left_injective UpperHalfPlane.I)
    (by simpa using he)
  exact hqr.1.ne' hqzero

/-- A nontrivial actual horizontal shift group has a genuine least positive
period, and every period is its integral multiple. -/
theorem horizontalShifts_positive_generator (P : ℝ) (hP : 0 < P)
    (hshift : P ∈ horizontalShifts Γ) :
    ∃ q : ℝ, IsLeast {s : ℝ | s ∈ horizontalShifts Γ ∧ 0 < s} q ∧
      horizontalShifts Γ = AddSubgroup.zmultiples q := by
  obtain ⟨r,hr,hgap⟩ := horizontalShifts_isolated_zero Γ
  have hbot : horizontalShifts Γ ≠ ⊥ := by
    intro he
    rw [he] at hshift
    exact hP.ne' (by simpa using hshift)
  obtain ⟨q,hq⟩ := AddSubgroup.exists_isLeast_pos hbot hr hgap
  refine ⟨q,hq,?_⟩
  rw [AddSubgroup.zmultiples_eq_closure]
  exact AddSubgroup.cyclic_of_min hq

end WP.Geometry.HyperbolicCusps
