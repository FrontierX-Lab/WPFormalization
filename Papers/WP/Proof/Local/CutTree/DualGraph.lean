import Papers.WP.Proof.Local.CutTree.Regions
import Papers.WP.Proof.Local.V5TreeActions

/-! The dual graph is defined on ACTUAL upstairs complement components.
Adjacency is actual shared lifted geodesic frontier, not a chosen abstract
tree or a supplied representation. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.CutTree
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

def IsSimpleCut : Prop :=
  (∀ i, Set.InjOn (fun t : ℝ => projection Gamma ((cut i).axis t)) (Ico 0 (cut i).period)) ∧
    ∀ i j, i ≠ j → Disjoint (pslAxisTrace Gamma (cut i)) (pslAxisTrace Gamma (cut j))

abbrev LiftedWall :=
  {L : Set ℍ // ∃ i : Fin m, ∃ g : Deck Gamma,
    L = (fun z : ℍ => (g : PSL2) • z) '' range (cut i).axis}

def wallStabilizer (L : LiftedWall Gamma cut) : Subgroup (Deck Gamma) :=
  MulAction.stabilizer (Deck Gamma) L.val

theorem preimage_downstairsCut_eq_liftedWalls :
    projection Gamma ⁻¹' downstairsCut Gamma cut = ⋃ L : LiftedWall Gamma cut, L.val := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨z, hz, he⟩ := hi
    obtain ⟨g, hg⟩ := (projection_eq_iff Gamma z p).mp he
    exact mem_iUnion.mpr ⟨⟨(fun x : ℍ => (g : PSL2) • x) '' range (cut i).axis,
      i, g, rfl⟩, z, hz, hg⟩
  · intro hp
    obtain ⟨L, hp⟩ := mem_iUnion.mp hp
    obtain ⟨i, g, hL⟩ := L.property
    rw [hL] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    exact mem_iUnion.mpr ⟨i, z, hz, (projection_smul Gamma g z).symm⟩

def dualGraph : SimpleGraph (Vertex Gamma cut) where
  Adj c d := c ≠ d ∧ ∃ L : LiftedWall Gamma cut,
    L.val ⊆ frontier (componentRegion Gamma cut c) ∧
      L.val ⊆ frontier (componentRegion Gamma cut d)
  symm := ⟨by
    rintro c d ⟨hne, L, hc, hd⟩
    exact ⟨hne.symm, L, hd, hc⟩⟩
  loopless := ⟨fun c h => h.1 rfl⟩

/-- Pointwise stabilizer of the genuine dual edge. -/
def edgeStabilizer (c d : Vertex Gamma cut) : Subgroup (Deck Gamma) :=
  componentStabilizer Gamma cut c ⊓ componentStabilizer Gamma cut d

abbrev DownstairsPoint := ↥(downstairsCut Gamma cut)ᶜ
abbrev DownstairsVertex := ConnectedComponents (DownstairsPoint Gamma cut)

def projectCutPoint (z : CutPoint Gamma cut) : DownstairsPoint Gamma cut :=
  ⟨projection Gamma z.val, z.property⟩

theorem continuous_projectCutPoint : Continuous (projectCutPoint Gamma cut) :=
  ((continuous_projection Gamma).comp continuous_subtype_val).subtype_mk _

def downstairsComponent : Vertex Gamma cut → DownstairsVertex Gamma cut :=
  Quotient.map (projectCutPoint Gamma cut) (by
    intro x y hxy
    change connectedComponent (projectCutPoint Gamma cut x) =
      connectedComponent (projectCutPoint Gamma cut y)
    apply connectedComponent_eq_iff_mem.mpr
    exact (continuous_projectCutPoint Gamma cut).mapsTo_connectedComponent y
      (connectedComponent_eq_iff_mem.mp hxy))

theorem downstairsComponent_surjective : Function.Surjective (downstairsComponent Gamma cut) := by
  intro c
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨z, hz⟩ := projection_surjective Gamma p.val
  have hzc : z ∈ cutOpen Gamma cut := by
    change projection Gamma z ∉ downstairsCut Gamma cut
    rw [hz]
    exact p.property
  refine ⟨ConnectedComponents.mk ⟨z, hzc⟩, ?_⟩
  change ConnectedComponents.mk (projectCutPoint Gamma cut ⟨z, hzc⟩) = ConnectedComponents.mk p
  congr 1
  exact Subtype.ext hz

end WP.V5.Local.CutTree
