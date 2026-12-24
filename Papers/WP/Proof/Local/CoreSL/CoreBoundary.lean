import Papers.WP.Proof.Local.CoreSL.BoundaryPoints
import Papers.WP.Proof.Local.CoreMarking.Boundary

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel

/-- The full actual boundary-point dictionary for a given lift and the same
literal core domain. It retains the complete subgroup quotient, not its shadow
in a larger ambient surface. -/
def physicalCoreHomeomorph (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (C : Set ℍ) (he : C=CoreCover.coreDomain Gamma.val.group) :
    PhysicalBoundary l.group C ≃ₜ CoreBoundary Gamma := by
  refine ((quotientHomeomorph Gamma l).image _).trans (Homeomorph.setCongr ?_)
  rw [Set.image_image]
  change projection Gamma '' _root_.frontier C = projection Gamma '' _root_.frontier (CoreCover.coreDomain Gamma.val.group)
  rw [he]

@[simp] lemma physicalCoreHomeomorph_val (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (C : Set ℍ) (he : C=CoreCover.coreDomain Gamma.val.group) (p : PhysicalBoundary l.group C) :
    (physicalCoreHomeomorph Gamma l C he p).val=quotientHomeomorph Gamma l p.val := rfl

/-- The induced bijection of ACTUAL connected components, fixed on points. -/
def componentEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [Continuous.connectedComponentsMap_mk,Homeomorph.symm_apply_apply]
  right_inv c := by
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [Continuous.connectedComponentsMap_mk,Homeomorph.apply_symm_apply]

@[simp] lemma componentEquiv_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : componentEquiv e (ConnectedComponents.mk x)=ConnectedComponents.mk (e x) := rfl

end WP.V5.Local.CoreSL
