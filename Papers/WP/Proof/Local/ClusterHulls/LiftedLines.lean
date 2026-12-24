import Papers.WP.Proof.Local.ClusterHulls.LineFamilies

/-! Actual deck translates of the fixed primitive axes in one actual
connected component of the lifted finite trace graph. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Topology
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.ClusterHulls
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (s : Finset B.curves.Primitive)

def componentLines (c : ConnectedComponents (B.surface.project ⁻¹' carrier B s)) : LineFamily :=
  {L | ∃ γ ∈ s, ∃ g : B.surface.Γ,
    L = g.val '' range (B.curves.representative γ).axis ∧
      L ⊆ liftedCarrierComponent B s c}

theorem componentLines_are_lines (c : ConnectedComponents (B.surface.project ⁻¹' carrier B s))
    (L : Set ℍ) (hL : L ∈ componentLines B s c) : IsLine L := by
  obtain ⟨γ, _, g, rfl, _⟩ := hL
  exact isLine_image g.val ⟨_, (B.curves.representative γ).isometry, rfl⟩

theorem project_deck (hc : B.surface.domain = univ) (g : B.surface.Γ) (z : ℍ) :
    B.surface.project (g.val z) = B.surface.project z := by
  exact ((B.surface.fibers z (hc ▸ mem_univ z) (g.val z) (hc ▸ mem_univ _)).2
    ⟨g, rfl⟩).symm

theorem axis_in_graph (hc : B.surface.domain = univ) (γ : B.curves.Primitive) (hγ : γ ∈ s)
    (g : B.surface.Γ) (t : ℝ) :
    g.val ((B.curves.representative γ).axis t) ∈ B.surface.project ⁻¹' carrier B s := by
  change B.surface.project (g.val ((B.curves.representative γ).axis t)) ∈ carrier B s
  rw [project_deck B hc]
  exact mem_iUnion₂.mpr ⟨γ, hγ, _, mem_range_self t, rfl⟩

theorem whole_axis_in_component (hc : B.surface.domain = univ) (γ : B.curves.Primitive)
    (hγ : γ ∈ s) (g : B.surface.Γ)
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B s)) (t₀ : ℝ)
    (h₀ : g.val ((B.curves.representative γ).axis t₀) ∈ liftedCarrierComponent B s c) :
    g.val '' range (B.curves.representative γ).axis ⊆ liftedCarrierComponent B s c := by
  let f : ℝ → B.surface.project ⁻¹' carrier B s := fun t =>
    ⟨g.val ((B.curves.representative γ).axis t), axis_in_graph B s hc γ hγ g t⟩
  have hf : Continuous f :=
    (g.val.continuous.comp (B.curves.representative γ).isometry.continuous).subtype_mk _
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  refine ⟨axis_in_graph B s hc γ hγ g t, ?_⟩
  have he : ConnectedComponents.mk (f t) = ConnectedComponents.mk (f t₀) := by
    apply ConnectedComponents.coe_eq_coe'.mpr
    apply hf.mapsTo_connectedComponent t₀
    simp only [PreconnectedSpace.connectedComponent_eq_univ, mem_univ]
  exact he.trans h₀.2

theorem lineUnion_componentLines (hc : B.surface.domain = univ)
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B s)) :
    lineUnion (componentLines B s c) = liftedCarrierComponent B s c := by
  apply Subset.antisymm
  · rintro x hx
    obtain ⟨L, hL, hxL⟩ := mem_iUnion₂.mp hx
    obtain ⟨γ, hγ, g, he, hsub⟩ := hL
    exact hsub hxL
  · intro x hx
    have hxg : B.surface.project x ∈ carrier B s := hx.1
    obtain ⟨γ, hγ, q, ⟨t, rfl⟩, he⟩ := mem_iUnion₂.mp hxg
    obtain ⟨g, hg⟩ := (B.surface.fibers ((B.curves.representative γ).axis t)
      ((B.curves.representative γ).in_domain t) x (hc ▸ mem_univ x)).1 he
    let L := g.val '' range (B.curves.representative γ).axis
    have hL : L ⊆ liftedCarrierComponent B s c :=
      whole_axis_in_component B s hc γ hγ g c t (by rw [hg]; exact hx)
    exact mem_iUnion₂.mpr ⟨L, ⟨γ, hγ, g, rfl, hL⟩, _, mem_range_self t, hg⟩

end WP.V5.Local.ClusterHulls
