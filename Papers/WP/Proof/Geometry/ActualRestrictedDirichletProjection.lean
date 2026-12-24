import Papers.WP.Proof.Geometry.ActualSideGluingQuotient
import Mathlib.Topology.LocalAtTarget

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (Y : Set (OrbitSurface Γ))

/-- The original Dirichlet lift, with its genuine projection to the chosen surface set. -/
def actualDirichletLiftProjection (z : dirichletLift Γ o Y) : Y :=
  ⟨OrbitSurface.projection Γ z, z.property.2⟩

/-- Only the placement of the original two subtype conditions is changed. -/
def actualDirichletLiftNesting : dirichletLift Γ o Y ≃ₜ
    ((fun z : dirichletCell Γ o => OrbitSurface.projection Γ z) ⁻¹' Y) := by
  exact {
    toFun := fun z => ⟨⟨z, z.property.1⟩, z.property.2⟩
    invFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

variable [DiscreteTopology Γ]

/-- Closedness restricts to the preimage of every set, without requiring Y closed. -/
theorem isClosedMap_actualDirichletLiftProjection :
    IsClosedMap (actualDirichletLiftProjection Γ o Y) :=
  ((isClosedMap_dirichlet_projection Γ o).restrictPreimage Y).comp
    (actualDirichletLiftNesting Γ o Y).isClosedMap

/-- The original lifted region projects onto every chosen subset of the orbit surface. -/
theorem surjective_actualDirichletLiftProjection :
    Function.Surjective (actualDirichletLiftProjection Γ o Y) := by
  intro y
  have hm : (y : OrbitSurface Γ) ∈ OrbitSurface.projection Γ '' dirichletLift Γ o Y := by
    rw [projection_image_dirichletLift]
    exact y.property
  obtain ⟨z, hz, he⟩ := hm
  exact ⟨⟨z, hz⟩, Subtype.ext he⟩

/-- The actual restricted projection is quotient because it is closed and surjective. -/
theorem isQuotientMap_actualDirichletLiftProjection :
    IsQuotientMap (actualDirichletLiftProjection Γ o Y) := by
  apply (isClosedMap_actualDirichletLiftProjection Γ o Y).isQuotientMap
  · exact ((OrbitSurface.continuous_projection Γ).comp continuous_subtype_val).subtype_mk _
  · exact surjective_actualDirichletLiftProjection Γ o Y

variable (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)

/-- The preimage of the actual chosen surface set inside PF ∩ openDisk. -/
def actualRestrictedKleinCell : Set (actualKleinCell Γ o F) :=
  actualKleinProjection Γ o F hD ⁻¹' Y

def actualRestrictedKleinProjection : actualRestrictedKleinCell Γ o Y F hD → Y :=
  Y.restrictPreimage (actualKleinProjection Γ o F hD)

/-- The original Klein coordinates restrict to the original Dirichlet lift of Y. -/
def actualRestrictedKleinHomeomorph : dirichletLift Γ o Y ≃ₜ
    actualRestrictedKleinCell Γ o Y F hD :=
  (actualDirichletLiftNesting Γ o Y).trans
    ((actualKleinCellHomeomorph Γ o F hD).subtype (fun z => by
      change OrbitSurface.projection Γ z ∈ Y ↔
        OrbitSurface.projection Γ ((actualKleinCellHomeomorph Γ o F hD).symm
          (actualKleinCellHomeomorph Γ o F hD z)) ∈ Y
      rw [Homeomorph.symm_apply_apply]))

omit [DiscreteTopology Γ] in
@[simp] theorem actualRestrictedKleinHomeomorph_apply (z : dirichletLift Γ o Y) :
    (((actualRestrictedKleinHomeomorph Γ o Y F hD z :
      actualRestrictedKleinCell Γ o Y F hD) : actualKleinCell Γ o F) : ℂ) = klein z := rfl

omit [DiscreteTopology Γ] in
/-- A literal identification with K(D ∩ q⁻¹Y), retaining the original ambient points. -/
theorem klein_image_dirichletLift_eq_restricted :
    klein '' dirichletLift Γ o Y =
      (Subtype.val : actualKleinCell Γ o F → ℂ) '' actualRestrictedKleinCell Γ o Y F hD := by
  let e := actualRestrictedKleinHomeomorph Γ o Y F hD
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(e ⟨z, hz⟩).val, (e ⟨z, hz⟩).property, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    let z := e.symm ⟨w, hw⟩
    refine ⟨z, z.property, ?_⟩
    exact congrArg (fun v : actualRestrictedKleinCell Γ o Y F hD => ((v :
      actualKleinCell Γ o F) : ℂ)) (e.apply_symm_apply ⟨w, hw⟩)

/-- The original closed-map restriction theorem also applies in the actual Klein cell. -/
theorem isClosedMap_actualRestrictedKleinProjection :
    IsClosedMap (actualRestrictedKleinProjection Γ o Y F hD) :=
  ((isClosedMap_dirichlet_projection Γ o).comp
    (actualKleinCellHomeomorph Γ o F hD).symm.isClosedMap).restrictPreimage Y

theorem isQuotientMap_actualRestrictedKleinProjection :
    IsQuotientMap (actualRestrictedKleinProjection Γ o Y F hD) :=
  (isClosedMap_actualRestrictedKleinProjection Γ o Y F hD).isQuotientMap
    (isQuotientMap_actualKleinProjection Γ o F hD).continuous.restrictPreimage
    (Function.Surjective.restrictPreimage Y
      (isQuotientMap_actualKleinProjection Γ o F hD).surjective)

end WP.Geometry.HyperbolicDirichlet
