import Papers.WP.Proof.Local.FunnelMover.Full
import Papers.WP.Proof.Local.NativeWordHull.FiniteWords

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.FunnelMover
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.Local.FunnelConfinement WP.V5.Local.NativeWordHull
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta UpperHalfPlane]
  (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
    (Ico 0 (Classes.length Delta c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c≠d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
  (z : UpperHalfPlane) (hz : z ∈ cutOpen Delta F)
local notation "S" => finiteCutQuotientSurface Delta hf F hs hd z hz

/-- FULL actual native nonannular word support forces a root-component
mover. The genuine interior word point is derived from the proved exact
full-core criterion; no component-mover or confinement field is assumed. -/
theorem native_full_support_forces_mover (h : DeckRegularity (S))
    (hCore : (S).domain=CoreCover.coreDomain (sourceDeck (S))) {j : ℕ}
    (a : Fin j → PSL2) (ha : ∀ i, a i ∈ sourceDeck (S)) (hFull : wordHullFillsDomain (S) a)
    (x : UpperHalfPlane) (hx : x∉(S).domain) :
    ∃ i, connectedComponentIn (S).domainᶜ x≠connectedComponentIn (S).domainᶜ (a i • x) := by
  obtain ⟨p,hp,_⟩ := (finiteCut_word_hull_iff_interior Delta hf F hs hd z hz h hCore a ha).mp hFull
  have hPoint : ∃ p ∈ interior (S).domain, (S).project p ∈ wordGraph (S) a := ⟨p,hp.1,hp.2⟩
  apply interior_word_point_forces_mover (S) (pieceDomain_geodesicallyConvex Delta F z)
    (pieceDomain_locallyGeodesicBoundary Delta F hs hd z hz) a _ hPoint x hx
  intro i
  exact source_deck_domain_image (S) ⟨a i,ha i⟩

/-- Exact R/2 root confinement for FULL literal word support on the actual
finite native core, in the actual Poincare metric. Positive boundary/funnel
extensions are not assigned finite area. All arities are retained; a zero
arity full-support premise is impossible by the previously proved criterion. -/
theorem native_full_support_root_confinement (h : DeckRegularity (S))
    (hCore : (S).domain=CoreCover.coreDomain (sourceDeck (S))) {j : ℕ}
    (a : Fin j → PSL2) (ha : ∀ i, a i ∈ sourceDeck (S)) (hFull : wordHullFillsDomain (S) a)
    (x : UpperHalfPlane) (hx : x∉(S).domain) (R : ℝ) (hWindow : ∀ i, dist x (a i • x)≤R) :
    infDist x (S).domain≤R/2 := by
  have hMover := native_full_support_forces_mover Delta hf F hs hd z hz h hCore a ha hFull x hx
  apply tuple_root_distance_le_half (S).domain a _ x hx R hWindow hMover
  intro i
  exact source_deck_domain_image (S) ⟨a i,ha i⟩

end WP.V5.Local.FunnelMover
