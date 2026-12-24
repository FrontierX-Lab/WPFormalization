import Papers.WP.Proof.Local.WordLines.Active

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.WordLines
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.V5.Local.WordGraphBorel WP.V5.Local.DeckPathBorel WP.V5.Local.TupleAnnular

/-- Every path in the ambient finite-word/PSL index already stays in the
actual active subgroup vertices, by its literal edge guards. Restriction to
those vertices preserves exactly the same paths, including length zero. -/
theorem all_active_paths_iff_all_ambient_paths {j : ℕ} (Gamma : SurfaceGroup)
    (a : Fin j → PSL2) (i : ShortWordIndex j) (hi : IsAxial (shortWordAt a i)) :
    (∀ g : Deck Gamma, Relation.ReflTransGen
      (fun u v : ActiveVertex Gamma a => (activeLine Gamma a u ∩ activeLine Gamma a v).Nonempty)
      (activeSeed Gamma a i hi) (activeTarget Gamma a i hi g)) ↔
    ∀ g : PSL2, g ∈ Gamma.val.group →
      Relation.ReflTransGen (deckEdge Prod.fst (wordAxisEdge j) (Gamma,a)) (i,1) (i,g) := by
  let P : ShortWordIndex j × PSL2 → Prop :=
    fun u => IsAxial (shortWordAt a u.1) ∧ u.2 ∈ Gamma.val.group
  let r := deckEdge Prod.fst (wordAxisEdge j) (Gamma,a)
  have hvertices : ∀ u v, r u v → P u ∧ P v := by
    intro u v h
    exact ⟨⟨h.2.2.1,h.1⟩,⟨h.2.2.2.1,h.2.1⟩⟩
  have he : (fun u v : ActiveVertex Gamma a => r u.val v.val) =
      (fun u v : ActiveVertex Gamma a => (activeLine Gamma a u ∩ activeLine Gamma a v).Nonempty) := by
    funext u v
    apply propext
    constructor
    · intro h
      exact h.2.2.2.2
    · intro h
      exact ⟨u.property.2,v.property.2,u.property.1,v.property.1,h⟩
  have hper (g : Deck Gamma) : Relation.ReflTransGen r (i,1) (i,g.val) ↔
      Relation.ReflTransGen
        (fun u v : ActiveVertex Gamma a => (activeLine Gamma a u ∩ activeLine Gamma a v).Nonempty)
        (activeSeed Gamma a i hi) (activeTarget Gamma a i hi g) := by
    have ht := reflTransGen_subtype_iff P r hvertices
      (activeSeed Gamma a i hi) (activeTarget Gamma a i hi g)
    rw [he] at ht
    exact ht
  constructor
  · intro h g hg
    exact (hper ⟨g,hg⟩).mpr (h ⟨g,hg⟩)
  · intro h g
    exact (hper g).mp (h g.val g.property)

/-- The original actual graph-component fills the SAME core exactly when
the PROVED Borel all-actual-deck word-path test holds. The path theorem's
measurability premise has been discharged in its own concrete consumer;
no support/Borel/statistical result is a source field here. -/
theorem word_hull_eq_core_iff_all_wordAxisPaths {j : ℕ} (Gamma : SurfaceGroup)
    (l : SL2Lift (Deck Gamma)) (a : Fin j → PSL2)
    (D : WordRootFamily Gamma (shortBasedWords a)) (i : ShortWordIndex j)
    (hi : IsAxial (shortWordAt a i)) {x : ℍ} (hx : x ∈ axisSet (shortWordAt a i))
    (hInt : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty) :
    WP.External.ShortSupportingPieceGeometry.closedGeodesicHull
        (connectedComponentIn (wordGraph Gamma (shortBasedWords a)) x) = CoreCover.coreDomain Gamma.val.group ↔
      ∀ g : PSL2, g ∈ Gamma.val.group →
        Relation.ReflTransGen (deckEdge Prod.fst (wordAxisEdge j) (Gamma,a)) (i,1) (i,g) :=
  (active_hull_eq_core_iff_paths Gamma l a D i hi hx hInt).trans
    (all_active_paths_iff_all_ambient_paths Gamma a i hi)

end WP.V5.Local.WordLines
