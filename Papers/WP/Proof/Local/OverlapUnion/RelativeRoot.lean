import Papers.WP.Proof.Local.OverlapUnion.LiftMonotonic
import Papers.WP.Proof.Local.FunnelMover.Native

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
universe u
namespace WP.V5.Stage1.OverlapUnion
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FunnelMover WP.V5.Local.NativeWordHull WP.V5.Local.SupportConjugation
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- A tuple full on its OWN true native core is confined relative to EVERY
larger actual core subgroup. Full support of the larger core is not assumed.
The exact R/2 estimate follows from own-core confinement and antitonicity
of infDist under the proved geometric core inclusion; no core diameter or
distance between the two roots is bounded or assumed. -/
theorem native_full_tuple_root_confined_in_larger_core
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta UpperHalfPlane]
    (hf : OrbitSurface.area Delta univ ≠ ⊤) (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z ∈ cutOpen Delta F)
    (h : DeckRegularity (finiteCutQuotientSurface Delta hf F hs hd z hz))
    (hCore : (finiteCutQuotientSurface Delta hf F hs hd z hz).domain =
      CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface Delta hf F hs hd z hz)))
    {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ sourceDeck (finiteCutQuotientSurface Delta hf F hs hd z hz))
    (hFull : wordHullFillsDomain (finiteCutQuotientSurface Delta hf F hs hd z hz) a)
    (K : Subgroup PSL2) (hK : sourceDeck (finiteCutQuotientSurface Delta hf F hs hd z hz) ≤ K)
    (x : ℍ) (R : ℝ) (hR : 0 ≤ R) (hWindow : ∀ i, dist x (a i • x) ≤ R) :
    infDist x (CoreCover.coreDomain K) ≤ R/2 := by
  have hMono : (finiteCutQuotientSurface Delta hf F hs hd z hz).domain ⊆
      CoreCover.coreDomain K := by
    rw [hCore]
    exact CoreCover.coreDomain_mono hK
  by_cases hx : x ∈ (finiteCutQuotientSurface Delta hf F hs hd z hz).domain
  · rw [infDist_zero_of_mem (hMono hx)]
    positivity
  · have hOwn := native_full_support_root_confinement Delta hf F hs hd z hz h hCore
      a ha hFull x hx R hWindow
    exact (infDist_le_infDist_of_subset hMono
      (finiteCutQuotientSurface Delta hf F hs hd z hz).domain_nonempty).trans hOwn

end WP.V5.Stage1.OverlapUnion
