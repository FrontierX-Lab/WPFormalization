import Papers.WP.Proof.Local.FiberLocalization.Window

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Local.FiberLocalization
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FixedTuple
open WP.V5.Local.FunnelMover WP.V5.Local.FunnelConfinement WP.V5.Local.SupportConjugation
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- Ordinary SAME-source core invariance at a literally equal effective
deck subgroup. Used as a proof argument of the actual radius definition. -/
theorem source_core_invariant (S : QuotientSurface) (Gamma : SurfaceGroup)
    (hGroup : sourceDeck S=Gamma.val.group) (g : Deck Gamma) : (g : PSL2) • S.domain=S.domain := by
  exact source_deck_domain_image S ⟨g.val,by rw [hGroup]; exact g.property⟩

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta UpperHalfPlane]
  (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
    (Ico 0 (Classes.length Delta c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c≠d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
  (z : UpperHalfPlane) (hz : z ∈ cutOpen Delta F)
local notation "S" => finiteCutQuotientSurface Delta hf F hs hd z hz

/-- The ACTUAL quotient-frame full-support observable has support in the
literal quotient core neighborhood, proved from native confinement. -/
theorem native_quotientTupleSum_vanishes_outside (h : DeckRegularity (S))
    (hCore : (S).domain=CoreCover.coreDomain (sourceDeck (S)))
    (Gamma : SurfaceGroup) (hGroup : sourceDeck (S)=Gamma.val.group)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (fr : FrameBundle Gamma)
    (hFar : frameBase Gamma fr ∉ coreNeighborhood Gamma (S).domain (source_core_invariant (S) Gamma hGroup) (R/2)) :
    quotientTupleSum Gamma R j (relativeCoreSubset (S) Gamma j)
      (relativeCoreSubset_invariant (S) h hCore Gamma hGroup j) f fr=0 := by
  induction fr using Quotient.inductionOn with
  | h x =>
    change tupleSum Gamma R j (relativeCoreSubset (S) Gamma j) f x=0
    apply native_tupleSum_vanishes_outside Delta hf F hs hd z hz h hCore Gamma hGroup R hR j f x
    change ¬infDist (x • UpperHalfPlane.I) (S).domain≤R/2 at hFar
    exact lt_of_not_ge hFar

end WP.V5.Local.FiberLocalization
