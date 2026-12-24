import Papers.WP.Proof.Local.FullWordCut.TupleNoncommuting

/-! A genuine actual B-union-B² common-component consequence. Ellipticity
and noncommutation are proved, not fields. The remaining specific geometric
IsSimpleCut premise is kept visible; no filled vertex/carrier is selected. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.FullWordCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) {j : ℕ} (a : Fin j → PSL2)
  (hΓ : ∀ i, a i ∈ (sourceGroup B.surface h).val.group)
  (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
  (P : SupportingPieceClassics B hc)
include hΓ

/-- The cutting family is built from exactly the original B∪B² catalog,
filled nonannular clusters and isolated simple annular words. No arbitrary
κ/carrier is substituted. The open IsSimpleCut obligation is indispensable. -/
theorem noncyclic_based_tuple_unique_component
    (hs : IsSimpleCut (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P))
    (hn : ¬IsCyclic (tupleGeneratedGroup a)) :
    ∃! c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P),
      tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h)
        (fullCutAxes B hc h (shortBasedWords a) D P) c).map (sourceGroup B.surface h).val.group.subtype := by
  have hletter (g : Deck (sourceGroup B.surface h))
      (hg : g ∈ CommonVertex.deckBasedLetters (sourceGroup B.surface h) a hΓ) :
      (g : PSL2) ∈ basedLetters a := by
    have hh : (g : PSL2) ∈
        (CommonVertex.deckBasedLetters (sourceGroup B.surface h) a hΓ).image
          (fun b : Deck (sourceGroup B.surface h) => (b : PSL2)) :=
      Finset.mem_image.mpr ⟨g, hg, rfl⟩
    rwa [CommonVertex.deckBasedLetters_image] at hh
  refine CommonVertex.actual_tuple_unique_vertex (sourceGroup B.surface h) a hΓ
    (fullCutAxes B hc h (shortBasedWords a) D P) hs ?_ ?_
    (noncyclic_tuple_has_noncommuting_entries (sourceGroup B.surface h) a hΓ hn)
  · intro g hg
    apply every_word_fixes_full_component B hc h (shortBasedWords a) D P hs g
    exact Finset.mem_union_left _ (hletter g hg)
  · intro g hg k hk
    apply every_word_fixes_full_component B hc h (shortBasedWords a) D P hs (g*k)
    exact Finset.mem_union_right _ (Finset.mem_mul.mpr
      ⟨(g : PSL2), hletter g hg, (k : PSL2), hletter k hk, rfl⟩)

end WP.V5.Local.FullWordCut
