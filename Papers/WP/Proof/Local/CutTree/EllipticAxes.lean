import Papers.WP.Proof.Local.CutTree.Classical
import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry

/-! PROVED geometry-to-ellipticity implications for the actual cut action.
They use entire real axes in actual components, not separate free conjugacy
classes. The later choice of a filled/supporting vertex is not concluded. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.CutTree
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

theorem continuous_axis_in_component (a : ℝ → ℍ) (ha : Continuous a)
    (hopen : ∀ t, a t ∈ cutOpen Gamma cut) :
    ∃ c : Vertex Gamma cut, ∀ t, a t ∈ componentRegion Gamma cut c := by
  let a' : ℝ → CutPoint Gamma cut := fun t => ⟨a t, hopen t⟩
  have hcont : Continuous a' := ha.subtype_mk _
  refine ⟨ConnectedComponents.mk (a' 0), fun t => ⟨hopen t, ?_⟩⟩
  apply ConnectedComponents.coe_eq_coe'.mpr
  apply hcont.mapsTo_connectedComponent 0
  simp only [PreconnectedSpace.connectedComponent_eq_univ, mem_univ]

theorem axial_in_component_fixes (g : Deck Gamma) (a : ℝ → ℍ) (P : ℝ)
    (ht : ∀ t, (g : PSL2) • a t = a (t + P)) (c : Vertex Gamma cut)
    (hc : ∀ t, a t ∈ componentRegion Gamma cut c) :
    g ∈ componentStabilizer Gamma cut c := by
  apply mem_componentStabilizer_of_point Gamma cut c g (a 0) (hc 0)
  rw [ht]
  exact hc (0 + P)

/-- If the TRUE closed word trace avoids the cut, its physical axis lies in
one actual lift component and the word fixes that component. -/
theorem axis_avoids_cut_elliptic (g : Deck Gamma) (hg : IsAxial (g : PSL2))
    (havoid : Disjoint (projection Gamma '' axisSet (g : PSL2)) (downstairsCut Gamma cut)) :
    ∃ c : Vertex Gamma cut, componentAction Gamma cut g c = c := by
  obtain ⟨a, ha, P, hp, ht⟩ := hg
  have he := axisSet_eq_range (g : PSL2) a ha P hp ht
  have hopen (t : ℝ) : a t ∈ cutOpen Gamma cut := by
    change projection Gamma (a t) ∉ downstairsCut Gamma cut
    intro hx
    apply Set.disjoint_left.mp havoid
      (show projection Gamma (a t) ∈ projection Gamma '' axisSet (g : PSL2) from
        ⟨a t, he.symm ▸ mem_range_self t, rfl⟩) hx
  obtain ⟨c, hc⟩ := continuous_axis_in_component Gamma cut a ha.continuous hopen
  exact ⟨c, axial_in_component_fixes Gamma cut g a P ht c hc⟩

theorem axial_preserves_axisSet (g : PSL2) (hg : IsAxial g) :
    (fun z : ℍ => g • z) '' axisSet g = axisSet g := by
  obtain ⟨a, ha, P, hp, ht⟩ := hg
  rw [axisSet_eq_range g a ha P hp ht]
  ext z
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t + P, (ht t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨a (t - P), mem_range_self _, by
      change g • a (t - P) = a t
      rw [ht, sub_add_cancel]⟩

/-- A boundary-axis word also fixes a genuine adjacent component. The
ordinary wall-side dictionary concerns the fixed cut only. -/
theorem axis_is_lifted_wall_elliptic (hsimple : IsSimpleCut Gamma cut)
    (g : Deck Gamma) (hg : IsAxial (g : PSL2)) (L : LiftedWall Gamma cut)
    (hL : axisSet (g : PSL2) = L.val) :
    ∃ c : Vertex Gamma cut, componentAction Gamma cut g c = c := by
  obtain ⟨_, _, _, _, hsides⟩ := Classical.dual_cut_tree Gamma cut hsimple
  obtain ⟨c, d, _, _, _, hstab⟩ := hsides L
  have hwall : g ∈ wallStabilizer Gamma cut L := by
    change g • L.val = L.val
    change (fun z : ℍ => (g : PSL2) • z) '' L.val = L.val
    rw [← hL]
    exact axial_preserves_axisSet (g : PSL2) hg
  have he : g ∈ edgeStabilizer Gamma cut c d := hstab ▸ hwall
  exact ⟨c, he.1⟩

end WP.V5.Local.CutTree
