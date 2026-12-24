import Papers.WP.Proof.Local.Joint.PrimitiveAxes
import Mathlib.Topology.Connected.Clopen

/-! Actual upstairs cut components and their literal deck action. No tree,
support classification or simultaneous based conjugator is a field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.CutTree
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

def downstairsCut : Set (OrbitSurface Gamma) := ⋃ i, pslAxisTrace Gamma (cut i)
def cutOpen : Set ℍ := (projection Gamma ⁻¹' downstairsCut Gamma cut)ᶜ
abbrev CutPoint := ↥(cutOpen Gamma cut)
abbrev Vertex := ConnectedComponents (CutPoint Gamma cut)

def componentRegion (c : Vertex Gamma cut) : Set ℍ :=
  {z | ∃ hz : z ∈ cutOpen Gamma cut, ConnectedComponents.mk ⟨z, hz⟩ = c}

theorem cutOpen_deck (g : Deck Gamma) (z : ℍ) :
    (g : PSL2) • z ∈ cutOpen Gamma cut ↔ z ∈ cutOpen Gamma cut := by
  change projection Gamma (g • z) ∉ downstairsCut Gamma cut ↔
    projection Gamma z ∉ downstairsCut Gamma cut
  rw [projection_smul Gamma g z]

def pointMove (g : Deck Gamma) : CutPoint Gamma cut ≃ₜ CutPoint Gamma cut where
  toFun z := ⟨(g : PSL2) • z.val, (cutOpen_deck Gamma cut g z.val).mpr z.property⟩
  invFun z := ⟨((g⁻¹ : Deck Gamma) : PSL2) • z.val,
    (cutOpen_deck Gamma cut g⁻¹ z.val).mpr z.property⟩
  left_inv z := by apply Subtype.ext; exact inv_smul_smul (g : PSL2) z.val
  right_inv z := by apply Subtype.ext; exact smul_inv_smul (g : PSL2) z.val
  continuous_toFun := ((isometry_smul ℍ (g : PSL2)).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((isometry_smul ℍ ((g⁻¹ : Deck Gamma) : PSL2)).continuous.comp
    continuous_subtype_val).subtype_mk _

private def mapComponents {X : Type*} [TopologicalSpace X] (e : X ≃ₜ X) :
    ConnectedComponents X → ConnectedComponents X :=
  Quotient.map e (by
    intro x y hxy
    change connectedComponent (e x) = connectedComponent (e y)
    apply connectedComponent_eq_iff_mem.mpr
    exact e.continuous.mapsTo_connectedComponent y (connectedComponent_eq_iff_mem.mp hxy))

private def permComponents {X : Type*} [TopologicalSpace X] (e : X ≃ₜ X) :
    Equiv.Perm (ConnectedComponents X) where
  toFun := mapComponents e
  invFun := mapComponents e.symm
  left_inv c := by
    refine Quotient.inductionOn c ?_
    intro x
    change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
    rw [e.symm_apply_apply]
  right_inv c := by
    refine Quotient.inductionOn c ?_
    intro x
    change ConnectedComponents.mk (e (e.symm x)) = ConnectedComponents.mk x
    rw [e.apply_symm_apply]

/-- Precisely the permutation induced by translating the ACTUAL upstairs
complement. It is not a supplied abstract representation. -/
def componentAction : Deck Gamma →* Equiv.Perm (Vertex Gamma cut) where
  toFun g := permComponents (pointMove Gamma cut g)
  map_one' := by
    apply Equiv.ext
    intro c
    refine Quotient.inductionOn c ?_
    intro z
    change ConnectedComponents.mk (pointMove Gamma cut 1 z) = ConnectedComponents.mk z
    congr 1
    apply Subtype.ext
    exact one_smul PSL2 z.val
  map_mul' g k := by
    apply Equiv.ext
    intro c
    refine Quotient.inductionOn c ?_
    intro z
    change ConnectedComponents.mk (pointMove Gamma cut (g * k) z) =
      ConnectedComponents.mk (pointMove Gamma cut g (pointMove Gamma cut k z))
    congr 1
    apply Subtype.ext
    exact mul_smul (g : PSL2) (k : PSL2) z.val

@[simp] theorem componentAction_mk (g : Deck Gamma) (z : CutPoint Gamma cut) :
    componentAction Gamma cut g (ConnectedComponents.mk z) =
      ConnectedComponents.mk (pointMove Gamma cut g z) := rfl

instance vertexMulAction : MulAction (Deck Gamma) (Vertex Gamma cut) :=
  MulAction.compHom _ (componentAction Gamma cut)

def componentStabilizer (c : Vertex Gamma cut) : Subgroup (Deck Gamma) :=
  MulAction.stabilizer (Deck Gamma) c

theorem mem_componentStabilizer_iff (c : Vertex Gamma cut) (g : Deck Gamma) :
    g ∈ componentStabilizer Gamma cut c ↔ componentAction Gamma cut g c = c := Iff.rfl

theorem component_fixed_of_point (g : Deck Gamma) (c : Vertex Gamma cut)
    (z : CutPoint Gamma cut) (hz : ConnectedComponents.mk z = c)
    (hgz : ConnectedComponents.mk (pointMove Gamma cut g z) = c) :
    g ∈ componentStabilizer Gamma cut c := by
  rw [mem_componentStabilizer_iff, ← hz, componentAction_mk]
  exact hgz.trans hz.symm

end WP.V5.Local.CutTree
