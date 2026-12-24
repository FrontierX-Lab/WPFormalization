import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MarkedQuotientTransport
open Set Filter
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups Topology

/-- A compact quotient carrier is covered by the projection of a genuine
compact upstairs carrier. This is a finite compact-neighborhood argument,
not a compactness assertion for the full infinite covering preimage. -/
theorem compact_lift_cover {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace X]
    (q : X → Y) (hq : IsOpenQuotientMap q) {K : Set Y} (hK : IsCompact K) :
    ∃ L : Set X, IsCompact L ∧ K ⊆ q '' L := by
  choose C hC hN using fun x : X => exists_compact_mem_nhds x
  have hcover : K ⊆ ⋃ x : X, q '' interior (C x) := by
    intro y _
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact mem_iUnion.mpr ⟨x,⟨x,mem_interior_iff_mem_nhds.mpr (hN x),rfl⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x => q '' interior (C x))
    (fun x => hq.isOpenMap _ isOpen_interior) hcover
  refine ⟨⋃ x∈s, C x,s.isCompact_biUnion (fun x _ => hC x),?_⟩
  intro y hy
  obtain ⟨x,hxs,z,hz,rfl⟩ := mem_iUnion₂.mp (hs hy)
  exact ⟨z,mem_iUnion₂.mpr ⟨x,hxs,interior_subset hz⟩,rfl⟩

theorem actual_raw_support_lift (Γ : Subgroup SL(2,ℝ))
    (u : ActualPDE.Surface Γ → ℂ) (hu : HasCompactSupport u) :
    ∃ K : Set ℍ, IsCompact K ∧ tsupport u ⊆ OrbitSurface.projection Γ '' K :=
  compact_lift_cover (OrbitSurface.projection Γ) (OrbitSurface.isOpenQuotientMap_projection Γ) hu

end WP.V5.Stage1.MarkedQuotientTransport
