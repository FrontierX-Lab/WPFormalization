import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasScalarRefinement

/-! The maps of actual triple intersections descend together, preserving
the original comparison on every triple. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves
namespace ActualAtlasSpans

variable {S T : Scheme.{0}} {J : Type} (P : ActualAtlasSpans S J)

/-- The cyclic rotation of the three charts naming an overlap. -/
abbrev rotate (x : J × J × J) : J × J × J := (x.2.1, x.2.2, x.1)

abbrev tripleAt (x : J × J × J) := P.triple x.1 x.2.1 x.2.2

abbrev tripleBaseAt (x : J × J × J) := P.tripleBase x.1 x.2.1 x.2.2

abbrev baseChangeTripleIsoAt (s : T ⟶ S) (x : J × J × J) :=
  P.baseChangeTripleIso s x.1 x.2.1 x.2.2

theorem scalarTripleIsoAt_inv_ground (s : T ⟶ S) (x : J × J × J) :
    (P.baseChangeTripleIsoAt s x).inv ≫ pullback.fst s (P.tripleBaseAt x) =
      (P.baseChange s).tripleBaseAt x := by
  rw [← P.baseChangeTripleIso_ground s x.1 x.2.1 x.2.2, Iso.inv_hom_id_assoc]

/-- Transport the actual triple transition to the scalar extension of the
initial triple, using its canonical pullback isomorphisms. -/
def scalarTripleMap (s : T ⟶ S) (x : J × J × J)
    (a : (P.baseChange s).tripleAt x ⟶ (P.baseChange s).tripleAt (rotate x)) :
    pullback s (P.tripleBaseAt x) ⟶ pullback s (P.tripleBaseAt (rotate x)) :=
  (P.baseChangeTripleIsoAt s x).hom ≫ a ≫ (P.baseChangeTripleIsoAt s (rotate x)).inv

theorem scalarTripleMap_ground (s : T ⟶ S) (x : J × J × J)
    (a : (P.baseChange s).tripleAt x ⟶ (P.baseChange s).tripleAt (rotate x))
    (ha : a ≫ (P.baseChange s).tripleBaseAt (rotate x) = (P.baseChange s).tripleBaseAt x) :
    P.scalarTripleMap s x a ≫ pullback.fst s (P.tripleBaseAt (rotate x)) =
      pullback.fst s (P.tripleBaseAt x) := by
  simp only [scalarTripleMap, Category.assoc, scalarTripleIsoAt_inv_ground, ha]
  exact P.baseChangeTripleIso_ground s _ _ _

variable {I : Type} [Category.{0} I] [IsCofiltered I]
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

abbrev tripleCone (x : J × J × J) :=
  actualBaseChangedAffineTransitionCone D t (P.tripleBaseAt x) c q hq

/-- The actual triple transition maps descend simultaneously after scalar
extension, with each original comparison preserved. -/
theorem exists_actualAtlasTripleMaps_at_finiteStage [Finite J]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    [∀ x, QuasiCompact (P.tripleBaseAt x)]
    [∀ x, QuasiSeparated (P.tripleBaseAt x)]
    [∀ x, LocallyOfFinitePresentation (P.tripleBaseAt x)]
    (hc : IsLimit c)
    (a : ∀ x, (P.baseChange q).tripleAt x ⟶ (P.baseChange q).tripleAt (rotate x))
    (ha : ∀ x, a x ≫ (P.baseChange q).tripleBaseAt (rotate x) =
      (P.baseChange q).tripleBaseAt x) :
    ∃ (i : I) (b : ∀ x, pullback (t.app i) (P.tripleBaseAt x) ⟶
        pullback (t.app i) (P.tripleBaseAt (rotate x))),
      ∀ x, b x ≫ pullback.fst (t.app i) (P.tripleBaseAt (rotate x)) =
          pullback.fst (t.app i) (P.tripleBaseAt x) ∧
        (P.tripleCone D t c q hq x).π.app i ≫ b x = P.scalarTripleMap q x (a x) ≫
          (P.tripleCone D t c q hq (rotate x)).π.app i := by
  have _ (x : J × J × J) : LocallyOfFinitePresentation (P.tripleBaseAt (rotate x)) :=
    inferInstance
  exact exists_finiteActualBaseChangedOverlapMaps_at_finiteStage D t c q hq hc
    P.tripleBaseAt (fun x ↦ P.tripleBaseAt (rotate x))
    (fun x ↦ P.scalarTripleMap q x (a x)) (fun x ↦ P.scalarTripleMap_ground q x (a x) (ha x))

end ActualAtlasSpans
end WP.AlgebraicGeometry.MarkedCurves
