import Papers.WP.Proof.Local.SupportConjugation.CoreGraph
import Papers.WP.Proof.Local.FixedTuple.Bounds

/-! An actual intrinsic graph-hull locus and its honest Borel tuple fiber.
The comparison to the paper's ambient normalized-carrier assignment is a
SEPARATE own geometric theorem, not a field or an assertion of this module. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.FixedTuple
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Restriction to the actual domain is essential: a quotient presentation's
total project map outside its finite core is only an arbitrary totalization. -/
def upstairsGraph (S : QuotientSurface.{u}) (G : Set S.Point) : Set ℍ :=
  S.domain ∩ S.project ⁻¹' G

def liftedGraphComponent (S : QuotientSurface.{u}) (G : Set S.Point)
    (c : ConnectedComponents (upstairsGraph S G)) : Set ℍ :=
  {p | ∃ hp : p ∈ upstairsGraph S G, ConnectedComponents.mk ⟨p,hp⟩=c}

/-- Literal actual convex-support criterion for a finite-core graph.
No index, abstract type, limiting law or arbitrary group decoder appears. -/
def graphHullFillsDomain (S : QuotientSurface.{u}) (G : Set S.Point) : Prop :=
  ∃ c : ConnectedComponents (upstairsGraph S G),
    closedGeodesicHull (liftedGraphComponent S G c)=S.domain

def wordHullFillsDomain (S : QuotientSurface.{u}) {j : ℕ} (a : Fin j → PSL2) : Prop :=
  graphHullFillsDomain S (wordGraph S a)

/-- This ACTUAL intrinsic graph-hull locus is conjugation invariant by the
proved word-graph equality. It is not assumed as a new support interface. -/
theorem wordHullFillsDomain_conjugate (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S)) {j : ℕ}
    (a : Fin j → PSL2) (ha : ∀ i, a i ∈ sourceDeck S) (g : Deck (sourceGroup S h)) :
    wordHullFillsDomain S (fun i => (g : PSL2)*a i*(g : PSL2)⁻¹) ↔ wordHullFillsDomain S a := by
  unfold wordHullFillsDomain
  rw [core_wordGraph_conjugate S h hCore a ha g]

/-- Literal subset of the fixed ACTUAL primitive deck tuples. Its comparison
with all ambient full-support tuples remains a separate unproved target. -/
def coreFullSupportSubset (S : QuotientSurface.{u}) (h : DeckRegularity S) (j : ℕ) :
    Set (PrimitiveDeckTuple (sourceGroup S h) j) :=
  {a | wordHullFillsDomain S (fun i => (a.val i : PSL2))}

theorem coreFullSupportSubset_invariant (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S)) (j : ℕ) :
    ConjugationInvariant (sourceGroup S h) j (coreFullSupportSubset S h j) := by
  intro g a
  change wordHullFillsDomain S (fun i => (g : PSL2)*(a.val i : PSL2)*(g : PSL2)⁻¹) ↔ _
  exact wordHullFillsDomain_conjugate S h hCore _ (fun i => (a.val i).property) g

/-- A genuine Borel observable on the SAME complete oriented frame quotient,
with the source finite core used only to define its actual graph-hull subset. -/
theorem measurable_coreFullSupport_observable (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S)) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (quotientTupleSum (sourceGroup S h) R j (coreFullSupportSubset S h j)
      (coreFullSupportSubset_invariant S h hCore j) f) :=
  measurable_quotientTupleSum _ R j _ (coreFullSupportSubset_invariant S h hCore j) f hf

end WP.V5.Local.SupportConjugation
