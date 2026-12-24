import Papers.WP.Proof.Local.CutTree.Components
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Actual component regions, stabilizers and quotient cosets agree. This
is a PROVED group-action dictionary, not a common-carrier assumption. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.CutTree
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

theorem componentRegion_nonempty (c : Vertex Gamma cut) : (componentRegion Gamma cut c).Nonempty := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  exact ⟨z.val, z.property, rfl⟩

theorem componentRegion_injective : Function.Injective (componentRegion Gamma cut) := by
  intro c d he
  obtain ⟨z, hz, hzc⟩ := componentRegion_nonempty Gamma cut c
  have hd : z ∈ componentRegion Gamma cut d := he ▸ ⟨hz, hzc⟩
  obtain ⟨hz', hzd⟩ := hd
  exact hzc.symm.trans hzd

theorem componentRegion_move (g : Deck Gamma) (c : Vertex Gamma cut) :
    componentRegion Gamma cut (componentAction Gamma cut g c) =
      (fun z : ℍ => (g : PSL2) • z) '' componentRegion Gamma cut c := by
  ext z
  constructor
  · rintro ⟨hz, hzc⟩
    let z' : CutPoint Gamma cut := pointMove Gamma cut g⁻¹ ⟨z, hz⟩
    have hz' : ConnectedComponents.mk z' = c := by
      rw [show ConnectedComponents.mk z' =
        componentAction Gamma cut g⁻¹ (ConnectedComponents.mk ⟨z, hz⟩) from rfl, hzc]
      change g⁻¹ • (g • c) = c
      exact inv_smul_smul g c
    exact ⟨z'.val, ⟨z'.property, hz'⟩, smul_inv_smul (g : PSL2) z⟩
  · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
    refine ⟨(cutOpen_deck Gamma cut g y).mpr hy, ?_⟩
    change ConnectedComponents.mk (pointMove Gamma cut g ⟨y, hy⟩) = _
    rw [← componentAction_mk, hyc]

theorem mem_componentStabilizer_iff_region (c : Vertex Gamma cut) (g : Deck Gamma) :
    g ∈ componentStabilizer Gamma cut c ↔
      (fun z : ℍ => (g : PSL2) • z) '' componentRegion Gamma cut c =
        componentRegion Gamma cut c := by
  rw [mem_componentStabilizer_iff, ← componentRegion_move]
  exact ⟨fun he => congrArg _ he, fun he => componentRegion_injective Gamma cut he⟩

/-- Membership is witnessed by an actual point and its actual translate
remaining in the SAME component, with no individual-conjugacy shortcut. -/
theorem mem_componentStabilizer_of_point (c : Vertex Gamma cut) (g : Deck Gamma)
    (z : ℍ) (hz : z ∈ componentRegion Gamma cut c)
    (hgz : (g : PSL2) • z ∈ componentRegion Gamma cut c) :
    g ∈ componentStabilizer Gamma cut c := by
  obtain ⟨hz', hzc⟩ := hz
  obtain ⟨hgz', hgzc⟩ := hgz
  exact component_fixed_of_point Gamma cut g c ⟨z, hz'⟩ hzc hgzc

/-- The cosets are of the actual component's actual deck stabilizer. -/
def vertexOrbitEquivCoset (c : Vertex Gamma cut) :
    MulAction.orbit (Deck Gamma) c ≃ Deck Gamma ⧸ componentStabilizer Gamma cut c :=
  MulAction.orbitEquivQuotientStabilizer (Deck Gamma) c

@[simp] theorem vertexOrbitEquivCoset_symm (c : Vertex Gamma cut) (g : Deck Gamma) :
    ((vertexOrbitEquivCoset Gamma cut c).symm (QuotientGroup.mk g) : Vertex Gamma cut) =
      componentAction Gamma cut g c :=
  MulAction.orbitEquivQuotientStabilizer_symm_apply (Deck Gamma) c g

end WP.V5.Local.CutTree
