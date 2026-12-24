import Papers.WP.Proof.Local.CoreCover.ConvexAxes

/-! The actual closed hull of all genuine hyperbolic axes. Identity is
excluded by IsAxial; its minimum-displacement set would otherwise be all H². -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.CoreCover
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.External.ShortSupportingPieceGeometry

def axialUnion (H : Subgroup PSL2) : Set ℍ :=
  ⋃ g : H, ⋃ (_ : IsAxial (g : PSL2)), axisSet (g : PSL2)

def coreDomain (H : Subgroup PSL2) : Set ℍ := closedGeodesicHull (axialUnion H)

theorem hull_contains (W : Set ℍ) : W ⊆ closedGeodesicHull W := by
  intro z hz
  rw [closedGeodesicHull, mem_sInter]
  intro K hK
  exact hK.2.2 hz

theorem hull_minimal (W C : Set ℍ) (hc : IsClosed C)
    (hconv : geodesicallyConvex C) (hWC : W ⊆ C) : closedGeodesicHull W ⊆ C := by
  intro z hz
  exact (mem_sInter.mp hz) C ⟨hc,hconv,hWC⟩

theorem coreDomain_closed (H : Subgroup PSL2) : IsClosed (coreDomain H) := by
  apply isClosed_sInter
  intro K hK
  exact hK.1

theorem coreDomain_convex (H : Subgroup PSL2) : geodesicallyConvex (coreDomain H) := by
  intro a ha s t hs ht r hr
  rw [coreDomain, closedGeodesicHull, mem_sInter]
  intro K hK
  exact hK.2.1 a ha s t ((mem_sInter.mp hs) K hK) ((mem_sInter.mp ht) K hK) r hr

theorem axisSet_subset_core (H : Subgroup PSL2) (g : PSL2) (hg : g ∈ H)
    (ha : IsAxial g) : axisSet g ⊆ coreDomain H := by
  intro z hz
  apply hull_contains
  exact mem_iUnion.mpr ⟨⟨g,hg⟩, mem_iUnion.mpr ⟨ha,hz⟩⟩

/-- Literal geometric convex-hull containment, with no peripheral-class
naming or group-theoretic stand-in for an actual axis. -/
theorem coreDomain_subset_invariant_convex (H : Subgroup PSL2) (C : Set ℍ)
    (hc : IsClosed C) (hconv : geodesicallyConvex C) (hne : C.Nonempty)
    (hinv : ∀ g : H, ∀ z ∈ C, (g : PSL2) • z ∈ C) : coreDomain H ⊆ C := by
  apply hull_minimal _ C hc hconv
  intro z hz
  obtain ⟨g,hz⟩ := mem_iUnion.mp hz
  obtain ⟨ha,hz⟩ := mem_iUnion.mp hz
  exact axisSet_subset_invariant_convex H C hc hconv hne hinv g g.property ha hz

theorem coreDomain_mono {H K : Subgroup PSL2} (hle : H ≤ K) : coreDomain H ⊆ coreDomain K := by
  apply hull_minimal _ _ (coreDomain_closed K) (coreDomain_convex K)
  intro z hz
  obtain ⟨g,hz⟩ := mem_iUnion.mp hz
  obtain ⟨ha,hz⟩ := mem_iUnion.mp hz
  exact axisSet_subset_core K g (hle g.property) ha hz

end WP.V5.Local.CoreCover
