import Papers.WP.Proof.Local.BoundaryWords.FiniteCutCriterion
import Papers.WP.Proof.Local.SupportConjugation.CoreGraph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.NativeWordHull
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.BasedCarrier WP.V5.Local.NativeCoreDeck
open WP.V5.Local.TupleAnnular WP.V5.Local.SupportConjugation WP.V5.Local.BoundaryWords
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (hf : OrbitSurface.area Delta univ ≠ ⊤) (F : Finset (Classes.Primitive Delta))
  (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
    (Ico 0 (Classes.length Delta c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
  (z : ℍ) (hz : z ∈ cutOpen Delta F)
local notation "BC" => OriginalBD.borderedGeometry Delta F z hz hf hs hd
local notation "S" => finiteCutQuotientSurface Delta hf F hs hd z hz

/-- The actual finite hyperbolic word graph on a genuine native core fills
that core iff an interior component does. Primitive-root existence is used
only in the proof to obtain a genuine finite catalogue, not in a definition
or as a desired boundary-exclusion/support assumption. All arities are kept. -/
theorem finiteCut_word_hull_iff_interior (h : DeckRegularity (S))
    (hCore : (S).domain=CoreCover.coreDomain (sourceDeck (S))) {j : ℕ}
    (a : Fin j → PSL2) (ha : ∀ i, a i ∈ sourceDeck (S)) :
    wordHullFillsDomain (S) a ↔
      ∃ p ∈ interior (S).domain ∩ (S).project ⁻¹' wordGraph (S) a,
        closedGeodesicHull (connectedComponentIn
          (interior (S).domain ∩ (S).project ⁻¹' wordGraph (S) a) p)=(S).domain := by
  obtain ⟨D⟩ := exists_wordRootFamily (sourceGroup (S) h) (shortBasedWords a)
    (fun w hw => shortBasedWords_mem_group a _ ha w hw)
  let G := coreClosedWordCatalog (S) (BC).curves h hCore (shortBasedWords a) D
  have hTr : carrier (BC) G=wordGraph (S) a :=
    coreClosedWordCatalog_trace (S) (BC).curves h hCore (shortBasedWords a) D
  change graphHullFillsDomain (S) (wordGraph (S) a) ↔ _
  rw [←hTr]
  exact finiteCut_graph_hull_iff_interior Delta hf F hs hd z hz G

end WP.V5.Local.NativeWordHull
