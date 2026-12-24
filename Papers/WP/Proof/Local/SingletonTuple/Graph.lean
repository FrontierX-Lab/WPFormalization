import Papers.WP.Proof.Local.CyclicSupport.Catalog
import Papers.WP.Proof.Local.SupportConjugation.FullSupport
import Papers.WP.Proof.Local.CuspLabels.Axial
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspFrontier

/-! The actual j=1 primitive tuple graph, with its axial filter retained.
The identity and parabolic displacement loci are never inserted as closed
geodesics. This is a physical graph identity, not a cyclic-core replacement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.SingletonTuple
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BasedCarrier WP.V5.Local.TupleAnnular WP.V5.Local.SupportConjugation
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

lemma singleton_short_words_cyclic (c : PSL2) :
    ∀ w ∈ shortBasedWords (fun _ : Fin 1 => c), w ∈ Subgroup.zpowers c := by
  exact shortBasedWords_mem_group _ _ (fun _ => Subgroup.mem_zpowers c)

lemma generator_mem_singleton_short_words (c : PSL2) :
    c ∈ shortBasedWords (fun _ : Fin 1 => c) := by
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩

/-- Every axial short word has exactly the generator's physical axis.
The root theorem is used only for genuine primitive elements of the same
deck group; no arbitrary cyclic subgroup replaces the actual graph hull. -/
lemma singleton_word_axis (B : BorderedGeometry.{u,v}) (h : DeckRegularity B.surface)
    (c : PSL2) (hp : IsPrimitiveIn (sourceGroup B.surface h).val.group c)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun _ : Fin 1 => c)))
    (w : axialWords (shortBasedWords (fun _ : Fin 1 => c))) :
    axisSet w.val = axisSet c := by
  have he := WP.V5.Local.CyclicSupport.cyclic_word_root_eq_or_inverse B h _ D c hp
    (singleton_short_words_cyclic c) w
  have hr : axisSet ((D w).root.deck : PSL2) = range (D w).root.axis :=
    axisSet_eq_range _ _ (D w).root.isometry _ (D w).root.period_pos (D w).root.translates
  rw [(D w).axisSet_eq, ← hr]
  rcases he with he | he
  · rw [he]
  · rw [he, WP.V5.Spectral.MarkedTwoCuspProof.inverse_axisSet]

/-- The source's actual j=1 graph of an axial primitive is its entire
physical closed-geodesic trace, including self intersections. -/
theorem singleton_wordGraph (B : BorderedGeometry.{u,v}) (h : DeckRegularity B.surface)
    (c : PSL2) (hp : IsPrimitiveIn (sourceGroup B.surface h).val.group c)
    (ha : IsAxial c) :
    wordGraph B.surface (fun _ : Fin 1 => c) = closedWordTrace B.surface c := by
  obtain ⟨D⟩ := exists_wordRootFamily (sourceGroup B.surface h)
    (shortBasedWords (fun _ : Fin 1 => c))
    (fun w hw => shortBasedWords_mem_group _ _ (fun _ => hp.1) w hw)
  ext p
  simp only [wordGraph, Set.mem_iUnion]
  constructor
  · rintro ⟨w, hw⟩
    change p ∈ B.surface.project '' axisSet w.val at hw
    rwa [singleton_word_axis B h c hp D w] at hw
  · intro hp'
    refine ⟨⟨c, Finset.mem_filter.mpr ⟨generator_mem_singleton_short_words c, ha⟩⟩, hp'⟩

/-- A nonaxial primitive contributes no fictitious trace, even though the
minimum-displacement locus of the identity itself is nonempty. -/
theorem singleton_wordGraph_empty (B : BorderedGeometry.{u,v})
    (h : DeckRegularity B.surface) (c : PSL2)
    (hp : IsPrimitiveIn (sourceGroup B.surface h).val.group c) (ha : ¬ IsAxial c) :
    wordGraph B.surface (fun _ : Fin 1 => c) = ∅ := by
  obtain ⟨D⟩ := exists_wordRootFamily (sourceGroup B.surface h)
    (shortBasedWords (fun _ : Fin 1 => c))
    (fun w hw => shortBasedWords_mem_group _ _ (fun _ => hp.1) w hw)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp'
  obtain ⟨w, _⟩ := Set.mem_iUnion.mp hp'
  have he := WP.V5.Local.CyclicSupport.cyclic_word_root_eq_or_inverse B h _ D c hp
    (singleton_short_words_cyclic c) w
  have hax := WP.V5.Local.CuspLabels.axis_isAxial (D w).root
  apply ha
  rcases he with he | he
  · rwa [he] at hax
  · have hi := WP.V5.Local.CuspLabels.isAxial_inv hax
    simpa only [he, inv_inv] using hi

end WP.V5.SingletonTuple
