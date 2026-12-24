import Papers.WP.Proof.Geometry.ActualNativeFaceMetric.PlanarLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.NativeFaceMetric
open Set _root_.Topology
open WP.Geometry.HyperbolicModel

/-- A set closed in the complement of an actual deleted graph acquires
no new closure point away from that graph. This is a set/topology theorem,
not an assumed geometric boundary catalogue. -/
theorem closure_subset_union_of_closed_complement
    {X : Type u} [TopologicalSpace X] (G A : Set X) (hsub : A ⊆ Gᶜ)
    (hc : IsClosed ((Subtype.val : {x : X // x ∉ G} → X) ⁻¹' A)) : closure A ⊆ A ∪ G := by
  obtain ⟨T,hT,he⟩ := isClosed_induced_iff.mp hc
  have hAT : A ⊆ T := by
    intro p hp
    have hq : (⟨p,hsub hp⟩ : {x : X // x ∉ G}) ∈ (Subtype.val : {x : X // x ∉ G} → X) ⁻¹' A := hp
    rw [←he] at hq
    exact hq
  have hcl : closure A ⊆ T := closure_minimal hAT hT
  intro p hp
  by_cases hG : p ∈ G
  · exact Or.inr hG
  · left
    have hq : (⟨p,hG⟩ : {x : X // x ∉ G}) ∈ (Subtype.val : {x : X // x ∉ G} → X) ⁻¹' T := hcl hp
    rw [he] at hq
    exact hq

/-- The genuine boundary of an open cover-section image projects to the
boundary of its original image. A finite point over an interior base point
cannot become a fake boundary of a different sheet. The proof uses actual
free deck fibres and an open translated sheet meeting the closure. -/
theorem cover_section_frontier_maps_frontier
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {X : Type u} [TopologicalSpace X] (i : X → OrbitSurface Γ)
    (hi : Function.Injective i) (L : C(X,ℍ)) (ho : IsOpenEmbedding L)
    (hp : ∀ x, OrbitSurface.projection Γ (L x) = i x) :
    frontier (range L) ⊆ OrbitSurface.projection Γ ⁻¹' frontier (range i) := by
  have him : OrbitSurface.projection Γ '' range L = range i := by
    rw [←Set.range_comp]
    exact congrArg Set.range (funext hp)
  intro z hz
  have hcl : OrbitSurface.projection Γ z ∈ closure (range i) := by
    rw [←him]
    exact mem_closure_image (OrbitSurface.continuous_projection Γ).continuousAt hz.1
  have hnot : OrbitSurface.projection Γ z ∉ range i := by
    rintro ⟨p,hp0⟩
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ (L p) z).mp ((hp p).trans hp0)
    let U : Set ℍ := (Homeomorph.smul (g : SL(2,ℝ))) '' range L
    have hU : IsOpen U := (Homeomorph.smul (g : SL(2,ℝ))).isOpenMap _ ho.isOpen_range
    have hzU : z ∈ U := ⟨L p,mem_range_self p,hg⟩
    obtain ⟨w,hwU,hwL⟩ := mem_closure_iff.mp hz.1 U hU hzU
    obtain ⟨q,⟨x,rfl⟩,hgw⟩ := hwU
    obtain ⟨y,hyw⟩ := hwL
    have hproj : OrbitSurface.projection Γ (L x) = OrbitSurface.projection Γ (L y) := by
      calc
        _ = OrbitSurface.projection Γ (g • L x) := (OrbitSurface.projection_smul Γ g _).symm
        _ = _ := congrArg (OrbitSurface.projection Γ) (hgw.trans hyw.symm)
    have hxy : x = y := hi ((hp x).symm.trans (hproj.trans (hp y)))
    have hfix : g • L x = L x := hgw.trans (hyw.symm.trans (congrArg L hxy.symm))
    have hg1 : g = 1 := IsCancelSMul.right_cancel g (1 : Γ) (L x)
      (by simpa only [one_smul] using hfix)
    have hzL : z ∈ range L := by
      rw [←hg]
      simpa only [hg1,one_smul] using (mem_range_self p : L p ∈ range L)
    apply hz.2
    rwa [ho.isOpen_range.interior_eq]
  exact ⟨hcl,fun h => hnot (interior_subset h)⟩

end WP.V5.Stage1.NativeFaceMetric
