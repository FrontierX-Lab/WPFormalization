import Papers.WP.Proof.Geometry.ActualUnitCuspCollars
import Papers.WP.Proof.Geometry.ActualUnitCuspCoordinates

/-! Standard width-one horocyclic tails on the original complete surface.
This includes the embedded height-two charts and the area-one-quarter
subtails used in the critical and residual spectral arguments. -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.ActualFilledNormal (unitCuspCut)

namespace WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ))

/-- Image of one genuine horizontal period above height `Y` in a
width-one cusp frame. -/
def actualStandardCuspTail (P : SL(2, ℝ)) (Y : ℝ) : Set (OrbitSurface Γ) :=
  OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y)

private theorem standardCuspTail_mono (P : SL(2, ℝ)) {Y Z : ℝ} (h : Y ≤ Z) :
    actualStandardCuspTail Γ P Z ⊆ actualStandardCuspTail Γ P Y :=
  image_mono (image_mono fun _ hz => ⟨hz.1, h.trans_lt hz.2⟩)

variable (P : SL(2, ℝ)) (γ : Γ)
  (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)

/-- The original cusp inclusion in logarithmic height coordinates. -/
def standardCuspCylinder (Y : ℝ) : AddCircle (1 : ℝ) × Ioi (Real.log Y) → OrbitSurface Γ :=
  fun p => actualCylinderInclusion Γ γ P 1 hForm (p.1, p.2.val)

private theorem standard_cylinder_apply (z : ℍ) :
    actualCylinderInclusion Γ γ P 1 hForm ((z.re : AddCircle (1 : ℝ)), Real.log z.im) =
      OrbitSurface.projection Γ (P • z) := by
  let E := parabolicQuotientHomeomorph P γ 1 hForm
  have he : E (OrbitSurface.projection _ (P • z)) =
      ((z.re : AddCircle (1 : ℝ)), Real.log z.im) := by
    simp [E, cuspCoordinates, horizontalCoordinates]
  change cuspInclusion Γ γ (E.symm _) = _
  rw [← he, E.symm_apply_apply, cuspInclusion_projection]

theorem range_standardCuspCylinder (Y : ℝ) (hY : 0 < Y) :
    range (standardCuspCylinder Γ P γ hForm Y) = actualStandardCuspTail Γ P Y := by
  ext p
  constructor
  · rintro ⟨⟨x,t⟩,rfl⟩
    let r := AddCircle.equivIco (1 : ℝ) 0 x
    let z : ℍ := ⟨⟨r.val, Real.exp t.val⟩, Real.exp_pos _⟩
    refine ⟨P • z, ⟨z, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · change r.val ∈ Ico (0 : ℝ) 1
      simpa only [abs_one, zero_add] using r.property
    · change Y < Real.exp t.val
      calc
        Y = Real.exp (Real.log Y) := (Real.exp_log hY).symm
        _ < Real.exp t.val := Real.exp_lt_exp.mpr t.property
    · rw [← standard_cylinder_apply Γ P γ hForm z]
      have hx : (z.re : AddCircle (1 : ℝ)) = x := AddCircle.coe_equivIco
      have ht : Real.log z.im = t.val := Real.log_exp _
      rw [hx,ht]
      rfl
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨((z.re : AddCircle (1 : ℝ)), ⟨Real.log z.im, Real.log_lt_log hY hz.2⟩), ?_⟩
    exact standard_cylinder_apply Γ P γ hForm z

include hForm in
/-- Taking one period does not change the image of the full open horoball. -/
theorem actualStandardCuspTail_eq_horoball (Y : ℝ) (hY : 0 < Y) :
    actualStandardCuspTail Γ P Y =
      OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' {z : ℍ | Y < z.im}) := by
  apply Set.Subset.antisymm
  · exact image_mono (image_mono fun _ hz => hz.2)
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [← range_standardCuspCylinder Γ P γ hForm Y hY]
    refine ⟨((z.re : AddCircle (1 : ℝ)), ⟨Real.log z.im, Real.log_lt_log hY hz⟩), ?_⟩
    exact standard_cylinder_apply Γ P γ hForm z

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem standardCuspCylinder_isOpenEmbedding (hγ : γ ∈ primitiveParabolics Γ)
    (Y : ℝ) (hY : 1 ≤ Y) :
    IsOpenEmbedding (standardCuspCylinder Γ P γ hForm Y) := by
  have hIncl : Ioi (Real.log Y) ⊆ Ioi (cuspCutHeight 1 unitCuspCut) := by
    rw [unit_cusp_cutHeight]
    exact Ioi_subset_Ioi (Real.log_nonneg hY)
  have hi : IsOpenEmbedding (Set.inclusion hIncl) :=
    IsOpenEmbedding.inclusion hIncl (isOpen_Ioi.preimage continuous_subtype_val)
  exact (actual_unit_cusp_isOpenEmbedding Γ γ P hForm hγ).comp
    (IsOpenEmbedding.id.prodMap hi)

include hForm in
/-- The exact physical area of any deeper standard tail. -/
theorem actualStandardCuspTail_area (hγ : γ ∈ primitiveParabolics Γ)
    (Y : ℝ) (hY : 1 ≤ Y) :
    OrbitSurface.area Γ (actualStandardCuspTail Γ P Y) = ENNReal.ofReal (1 / Y) := by
  have hp : 0 < Y := zero_lt_one.trans_le hY
  have h := actual_unit_cusp_log_coordinate_tail_area Γ P γ hγ hForm
    (Real.log Y) (Real.log_nonneg hY)
  rwa [Real.exp_log hp, Real.exp_neg, Real.exp_log hp, ← one_div] at h

/-- On a single actual surface, all real cusp classes have simultaneous
width-one charts. Every height `Y ≥ 1` gives disjoint open embedded tails
of exact area `1 / Y`, including `Y = 2` and `Y = 4`. -/
theorem actual_all_standard_cusp_tails :
    ∃ (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
      (P : ParabolicCuspClass Γ → SL(2, ℝ)),
      (∀ j, Quotient.mk (parabolicCuspSetoid Γ) (g j) = j) ∧
      ∃ hForm : ∀ j, inFrame (P j) (g j).val = unipotent 1 ∨
          inFrame (P j) (g j).val = -unipotent 1,
        ∀ (Y : ℝ), 1 ≤ Y →
          (∀ j, IsOpenEmbedding (standardCuspCylinder Γ (P j) (g j).val (hForm j) Y) ∧
            range (standardCuspCylinder Γ (P j) (g j).val (hForm j) Y) =
              actualStandardCuspTail Γ (P j) Y ∧
            OrbitSurface.area Γ (actualStandardCuspTail Γ (P j) Y) = ENNReal.ofReal (1 / Y)) ∧
          Pairwise (Disjoint on fun j => actualStandardCuspTail Γ (P j) Y) := by
  obtain ⟨g, P, hClass, hForm, _⟩ := actual_complete_unit_cusp_projection_area Γ
  refine ⟨g, P, hClass, hForm, fun Y hY => ⟨?_, ?_⟩⟩
  · intro j
    exact ⟨standardCuspCylinder_isOpenEmbedding Γ (P j) (g j).val (hForm j)
        (g j).property Y hY,
      range_standardCuspCylinder Γ (P j) (g j).val (hForm j) Y (zero_lt_one.trans_le hY),
      actualStandardCuspTail_area Γ (P j) (g j).val (hForm j) (g j).property Y hY⟩
  · intro j k hjk
    have hn : ¬ ∃ b : Γ, (g k).val = b * (g j).val * b⁻¹ ∨
        (g k).val = b * (g j).val⁻¹ * b⁻¹ := by
      intro he
      have hq := (parabolicCuspClass_eq_iff Γ (g j) (g k)).mpr he
      rw [hClass j, hClass k] at hq
      exact hjk hq
    exact (actual_distinct_unit_cusp_disjoint Γ (P j) (P k) _ _
      (g j).property (g k).property (hForm j) (hForm k) hn).mono
        (standardCuspTail_mono Γ (P j) hY) (standardCuspTail_mono Γ (P k) hY)

end WP.Geometry.HyperbolicCusps
