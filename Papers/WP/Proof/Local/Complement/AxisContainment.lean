import Papers.WP.Proof.Local.Complement.Classical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.Complement
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.BasedCarrier

/-- The group used here is the actual image of this actual stabilizer in
PSL. No individual free-homotopy membership is upgraded to based membership. -/
theorem stabilizer_axis_in_closure (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
    (hs : IsSimpleCut Gamma cut) (c : Vertex Gamma cut) (g : Deck Gamma)
    (hg : g ∈ componentStabilizer Gamma cut c) (hax : IsAxial (g : PSL2)) :
    axisSet (g : PSL2) ⊆ componentClosure Gamma cut c := by
  let H := (componentStabilizer Gamma cut c).map Gamma.val.group.subtype
  have hinv : ∀ b : H, ∀ z ∈ componentClosure Gamma cut c, (b : PSL2) • z ∈ componentClosure Gamma cut c := by
    intro b z hz
    obtain ⟨d,hd,he⟩ := Subgroup.mem_map.mp b.property
    rw [← he]
    exact componentClosure_invariant Gamma cut c d hd z hz
  exact axisSet_subset_invariant_convex H (componentClosure Gamma cut c) isClosed_closure
    (Classical.cut_component_geometry Gamma cut hs c).1
    (componentClosure_nonempty Gamma cut c) hinv g (Subgroup.mem_map.mpr ⟨g,hg,rfl⟩) hax

end WP.V5.Local.Complement
