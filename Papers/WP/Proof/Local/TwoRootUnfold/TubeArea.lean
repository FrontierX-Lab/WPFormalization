import Papers.WP.Proof.Local.TwoRootUnfold.BoundaryPeriods
import Papers.WP.Proof.Local.IntrinsicFiber.ClassicalTubeArea
import Papers.WP.Proof.Local.NativeCoreDeck.FiniteCut

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.TwoRootUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FiniteCut.IntrinsicBoundary
open WP.V5.Local.FiberLocalization

/-- The EXISTING ordinary tube-area theorem is instantiated on the SAME
actual finite cut, with its COMPLETE constructed formal boundary system and
EXACT original formal perimeter. The system precedes all radii. No arbitrary
beta, total-area finiteness of the complete cover, or own count estimate. -/
theorem actual_finite_cut_tube_area_with_whole_perimeter
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) [IsCancelSMul l.group ℍ]
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Delta F) (hf : OrbitSurface.area Delta univ ≠ ⊤)
    (hgroup : pieceGroup Delta F z=l.group)
    (hdomain : pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group) :
    let S := finiteCutQuotientSurface Delta hf F hs hd z hz
    ∃ (hDeck : sourceDeck S=Gamma.val.group) (k : ℕ) (beta : BoundarySystem Gamma k),
      (∑ i, beta.lengths i)=boundaryLength (boundaryRealization Delta F z hz hf hs hd) ∧
      k ≤ 2*F.card ∧
      ∀ r : ℝ, 0 ≤ r →
        area Gamma (coreNeighborhood Gamma S.domain (source_core_invariant S Gamma hDeck) r) =
          S.area univ+ENNReal.ofReal (boundaryLength (boundaryRealization Delta F z hz hf hs hd)*Real.sinh r) := by
  let S := finiteCutQuotientSurface Delta hf F hs hd z hz
  dsimp only
  have hDeck := WP.V5.Local.NativeCoreDeck.finite_cut_sourceDeck Delta hf F hs hd z hz
    Gamma.val.group l hgroup.symm
  have hCore : S.domain=CoreCover.coreDomain (sourceDeck S) := by
    rw [hDeck]
    exact hdomain
  obtain ⟨k,beta,hper,hk⟩ := exists_boundarySystem_of_cut_with_exact_period_sum
    Gamma l Delta F hs hd z hz hf hgroup hdomain
  refine ⟨hDeck,k,beta,hper,hk,?_⟩
  intro r hr
  have he := WP.V5.Local.IntrinsicFiber.Classical.native_core_neighborhood_area
    Delta hf F hs hd z hz Gamma hDeck hCore beta r hr
  rw [hper] at he
  exact he

/-- Honest transport along equality of the effective subgroup, retaining
all original real matrix and cut data. -/
theorem actual_finite_cut_tube_area_at_equal_effective_group
    (K : Subgroup PSL2) (Gamma : SurfaceGroup) (hGamma : Gamma.val.group=K)
    (l : SL2Lift K) [IsCancelSMul l.group ℍ]
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Delta F) (hf : OrbitSurface.area Delta univ ≠ ⊤)
    (hgroup : pieceGroup Delta F z=l.group) (hdomain : pieceDomain Delta F z=CoreCover.coreDomain K) :
    let S := finiteCutQuotientSurface Delta hf F hs hd z hz
    ∃ (hDeck : sourceDeck S=Gamma.val.group) (k : ℕ) (beta : BoundarySystem Gamma k),
      (∑ i, beta.lengths i)=boundaryLength (boundaryRealization Delta F z hz hf hs hd) ∧
      k ≤ 2*F.card ∧
      ∀ r : ℝ, 0 ≤ r →
        area Gamma (coreNeighborhood Gamma S.domain (source_core_invariant S Gamma hDeck) r) =
          S.area univ+ENNReal.ofReal (boundaryLength (boundaryRealization Delta F z hz hf hs hd)*Real.sinh r) := by
  cases hGamma
  exact actual_finite_cut_tube_area_with_whole_perimeter Gamma l Delta F hs hd z hz hf hgroup hdomain

end WP.V5.Stage1.TwoRootUnfold
