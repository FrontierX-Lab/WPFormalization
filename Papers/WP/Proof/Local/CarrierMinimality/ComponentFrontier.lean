import Papers.WP.Proof.Local.FilledComponent.ComponentTopology

/-! Actual component closure cannot acquire a different component's interior.
This basic topology is needed for competitor-cut minimality, including
self-paired projected boundary germs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CarrierMinimality
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.FilledComponent

variable (Gamma : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Gamma)

theorem closure_componentRegion_inter_cutOpen_subset (c : Vertex Gamma cut) :
    closure (componentRegion Gamma cut c) ∩ cutOpen Gamma cut ⊆ componentRegion Gamma cut c := by
  obtain ⟨z0,hz0⟩ := ConnectedComponents.surjective_coe c
  have hRep : componentRegion Gamma cut c =
      Subtype.val '' connectedComponent z0 := by
    rw [CutTree.componentRegion_eq_componentIn Gamma cut c z0 hz0,connectedComponentIn_eq_image z0.property]
  obtain ⟨K,hK,hEq⟩ := isClosed_induced_iff.mp (isClosed_connectedComponent : IsClosed (connectedComponent z0))
  have hRsub : componentRegion Gamma cut c ⊆ K := by
    rw [hRep]
    rintro x ⟨y,hy,rfl⟩
    change y ∈ Subtype.val ⁻¹' K
    rwa [hEq]
  rintro x ⟨hxcl,hxV⟩
  have hxK := (closure_minimal hRsub hK) hxcl
  rw [hRep]
  refine ⟨⟨x,hxV⟩,?_,rfl⟩
  rw [← hEq]
  exact hxK

/-- Its physical frontier lies in the actual full lifted cutting family.
The ordinary cut geometry supplies interior(closure R)=R, and no new
frontier/carrying identification is assumed. -/
theorem componentClosure_frontier_subset_cut (hs : IsSimpleCut Gamma cut) (c : Vertex Gamma cut) :
    frontier (componentClosure Gamma cut c) ⊆ projection Gamma ⁻¹' downstairsCut Gamma cut := by
  intro z hz
  by_contra hNotCut
  have hzV : z ∈ cutOpen Gamma cut := hNotCut
  have hClosed : IsClosed (componentClosure Gamma cut c) := isClosed_closure
  rw [hClosed.frontier_eq] at hz
  have hzR := closure_componentRegion_inter_cutOpen_subset Gamma cut c ⟨hz.1,hzV⟩
  exact hz.2 ((WP.V5.Local.Complement.Classical.cut_component_geometry Gamma cut hs c).2.symm ▸ hzR)

end WP.V5.Local.CarrierMinimality
