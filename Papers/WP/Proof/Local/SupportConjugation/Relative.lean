import Papers.WP.Proof.Local.SupportConjugation.FullSupport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FixedTuple WP.V5.Local.TupleIntegral
open WP.External.HyperbolicPacking

/-- The actual graph-hull locus read on a literally identified effective
deck group. No measurable decoder is used; the theorem below requires
EQUALITY to the source's actual deck subgroup. -/
def relativeCoreSubset (S : QuotientSurface.{u}) (Gamma : SurfaceGroup) (j : ℕ) :
    Set (PrimitiveDeckTuple Gamma j) :=
  {a | wordHullFillsDomain S (fun i => (a.val i : PSL2))}

theorem relativeCoreSubset_invariant (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (Gamma : SurfaceGroup) (hGroup : sourceDeck S=Gamma.val.group) (j : ℕ) :
    ConjugationInvariant Gamma j (relativeCoreSubset S Gamma j) := by
  intro g a
  let gS : Deck (sourceGroup S h) := ⟨g.val,by change (g : PSL2) ∈ sourceDeck S; rw [hGroup]; exact g.property⟩
  change wordHullFillsDomain S (fun i => (g : PSL2)*(a.val i : PSL2)*(g : PSL2)⁻¹) ↔ _
  exact wordHullFillsDomain_conjugate S h hCore _
    (fun i => by rw [hGroup]; exact (a.val i).property) gS

/-- Borel measurability of the ACTUAL graph-hull tuple observable on the
complete oriented quotient of that SAME literal subgroup. -/
theorem measurable_relativeCore_observable (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (Gamma : SurfaceGroup) (hGroup : sourceDeck S=Gamma.val.group)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (quotientTupleSum Gamma R j (relativeCoreSubset S Gamma j)
      (relativeCoreSubset_invariant S h hCore Gamma hGroup j) f) :=
  measurable_quotientTupleSum Gamma R j _ (relativeCoreSubset_invariant S h hCore Gamma hGroup j) f hf

/-- Concrete graph-hull fiber Haar19 on a fixed actual subgroup cover. The
native-core specialization discharges the exact hGroup equality separately.
This is not the outer paper carrier sum or the WP expectation formula. -/
theorem graph_hull_tuple_coset_unfolding (FH : FixedFrameHaarGeometry)
    (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (hGroup : sourceDeck S=(CosetUnfolding.subgroupSurface Gamma H).val.group)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in frameFundamentalSet Gamma,
      ∑' q : Deck Gamma ⧸ H, tupleSum (CosetUnfolding.subgroupSurface Gamma H) R j
        (relativeCoreSubset S (CosetUnfolding.subgroupSurface Gamma H) j) f
        ((q.out : PSL2)⁻¹*x) ∂modelFrameHaar)=
      ∫⁻ fr, quotientTupleSum (CosetUnfolding.subgroupSurface Gamma H) R j
        (relativeCoreSubset S (CosetUnfolding.subgroupSurface Gamma H) j)
        (relativeCoreSubset_invariant S h hCore _ hGroup j) f fr
        ∂frameMeasure (CosetUnfolding.subgroupSurface Gamma H) :=
  actual_tuple_coset_unfolding FH Gamma H R j _
    (relativeCoreSubset_invariant S h hCore _ hGroup j) f hf

end WP.V5.Local.SupportConjugation
