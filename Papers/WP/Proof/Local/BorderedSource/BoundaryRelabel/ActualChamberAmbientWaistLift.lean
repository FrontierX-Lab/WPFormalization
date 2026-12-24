import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedChamberCuffComparison

/-! A native ambient cuff in a retained chamber has a literal lifted
primitive in that chamber and in its original stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

variable (Γ : SurfaceGroup) {m : ℕ} (A : Fin m → PSLAxis Γ) (c : Vertex Γ A)

/-- An original cuff whose downstairs trace lies in the actual retained
chamber has an actual deck translate wholly in the based upstairs chamber. -/
theorem original_ambient_waist_lift_inside_chamber
    (p : PSLAxis Γ) (hTrace : curveTrace p ⊆ projection Γ '' componentRegion Γ A c) :
    ∃ d : Deck Γ, range (signedTranslatedPSLAxis p d false).axis ⊆ componentRegion Γ A c := by
  obtain ⟨x,hx,hProj⟩ := hTrace ⟨p.axis 0,mem_range_self 0,rfl⟩
  obtain ⟨d,hd⟩ := (projection_eq_iff Γ (p.axis 0) x).mp hProj.symm
  let p' := signedTranslatedPSLAxis p d false
  have hAxis : range p'.axis = (fun z : ℍ => (d : PSL2) • z) '' range p.axis :=
    signedTranslatedPSLAxis_range p d false
  have hX : x ∈ range p'.axis := hAxis.symm ▸ ⟨p.axis 0,mem_range_self 0,hd⟩
  have hInside : range p'.axis ⊆ cutOpen Γ A := by
    rw [hAxis]
    rintro y ⟨z,hz,rfl⟩
    obtain ⟨z',hz',hz''⟩ := hTrace ⟨z,hz,rfl⟩
    change projection Γ (d • z) ∉ downstairsCut Γ A
    rw [projection_smul,←hz'']
    exact hz'.1
  refine ⟨d,?_⟩
  rw [componentRegion_eq_componentIn Γ A c ⟨x,hx.1⟩ hx.2]
  exact (isPreconnected_range p'.isometry.continuous).subset_connectedComponentIn hX hInside

/-- A genuine axis in the actual based chamber is an original primitive
of its deck stabilizer, with the same physical parametrization and period. -/
theorem original_based_chamber_waist_same_primitive
    (p : PSLAxis Γ) (hp : InjOn (projection Γ ∘ p.axis) (Ico 0 p.period))
    (hInside : range p.axis ⊆ componentRegion Γ A c) :
    let S := componentSurface Γ A c
    let incl : Deck S →* Deck Γ := Subgroup.inclusion (subgroupPSL_le Γ (CutTree.componentStabilizer Γ A c))
    ∃ b : PSLAxis S,
      b.axis = p.axis ∧ b.period = p.period ∧ incl b.deck = p.deck ∧
      InjOn (projection S ∘ b.axis) (Ico 0 b.period) := by
  intro S incl
  have hPoint : p.axis 0 ∈ componentRegion Γ A c := hInside (mem_range_self 0)
  have hImage : (p.deck : PSL2) • p.axis 0 ∈ componentRegion Γ A c := by
    rw [p.translates]
    exact hInside (mem_range_self _)
  have hDeck := mem_componentStabilizer_of_point Γ A c p.deck (p.axis 0) hPoint hImage
  let d : Deck S := ⟨p.deck,Subgroup.mem_map.mpr ⟨p.deck,hDeck,rfl⟩⟩
  have hD : incl d = p.deck := Subtype.ext rfl
  let b : PSLAxis S := {
    deck := d
    axis := p.axis
    isometry := p.isometry
    period := p.period
    period_pos := p.period_pos
    translates := p.translates
    primitive := fun g k hk he => by
      apply p.primitive (incl g) k hk
      rw [←map_pow,he,hD] }
  refine ⟨b,rfl,rfl,hD,?_⟩
  intro s hs t ht he
  obtain ⟨g,hg⟩ := (projection_eq_iff S (b.axis s) (b.axis t)).mp he
  exact hp hs ht ((projection_eq_iff Γ (p.axis s) (p.axis t)).mpr ⟨incl g,hg⟩)

#print axioms original_ambient_waist_lift_inside_chamber
#print axioms original_based_chamber_waist_same_primitive

end WP.V5.BoundaryRelabelProposal
