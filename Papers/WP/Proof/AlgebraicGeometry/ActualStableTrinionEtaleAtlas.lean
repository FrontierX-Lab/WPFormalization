import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionArbitraryBase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexFppfStack
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedChartPullback

/-! The original three-pointed genus-zero stack has the complex point as an étale atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {S : Scheme.{0}} (p : S ⟶ ground) (F G : StableMarkedCurveFamily S 0 3)

@[instance_reducible]
private def homUnique : Unique (F ⟶ G) := by
  let a := actualStableTrinion_isTerminal p
  refine ⟨⟨a.from F ≫ inv (a.from G)⟩, ?_⟩
  intro x
  exact (cancel_mono (a.from G)).mp (a.hom_ext _ _)

@[instance_reducible]
private def uniqueSection (T : Over S) :
    Unique ((actualStableMarkedIsomorphismFppfSheaf F G).obj.obj (op T)) :=
  homUnique (T.hom ≫ p) (cartesianStableFamily F T.hom) (cartesianStableFamily G T.hom)

@[instance_reducible]
private def uniqueBaseMap (T : Over S) : Unique (T ⟶ Over.mk (𝟙 S)) := by
  refine ⟨⟨Over.homMk T.hom (Category.comp_id _)⟩, ?_⟩
  intro x
  ext1
  exact (Category.comp_id x.left).symm.trans (Over.w x)

/-- The actual marked isomorphism sheaf of any two trinions is represented
by the base itself, naturally for arbitrary scheme tests. -/
def actualStableTrinionDiagonal :
    (actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy (Over.mk (𝟙 S)) where
  homEquiv {T} := by
    let := uniqueBaseMap T
    let := uniqueSection p F G T
    exact Equiv.ofUnique _ _
  homEquiv_comp {T W} f k := by
    let := uniqueSection p F G T
    exact Subsingleton.elim _ _

/-- The chart is the original ordered trinion over the complex point. -/
def actualStableTrinionChart : StableMarkedCurveFamily ground 0 3 :=
  originalRelativeTrinionStableFamily (𝟙 ground)

/-- Pullback of the chart by any actual stable trinion is an isomorphism. -/
theorem actualStableTrinionChartPullback :
    ∃ Y : Over (pullback p (𝟙 ground)),
      Nonempty ((actualStableChartComparison p (𝟙 ground) F
        actualStableTrinionChart).obj.RepresentableBy Y) ∧
      IsIso (Y.hom ≫ pullback.fst p (𝟙 ground)) := by
  let l := pullback.fst p (𝟙 ground)
  let r := pullback.snd p (𝟙 ground)
  refine ⟨Over.mk (𝟙 _), ⟨actualStableTrinionDiagonal (l ≫ p)
    (cartesianStableFamily F l) (cartesianStableFamily actualStableTrinionChart r)⟩, ?_⟩
  change IsIso (𝟙 _ ≫ pullback.fst p (𝟙 ground))
  infer_instance

/-- The stack condition, proper diagonal and surjective étale atlas for the same
original three-pointed genus-zero moduli problem. -/
theorem actualStableTrinionEtaleAtlas :
    (actualStableComplexMarkedFamilyPseudofunctor 0 3).IsStack
        (Scheme.fppfTopology.over ground) ∧
    (∀ {T : Scheme.{0}} (_ : T ⟶ ground) (A B : StableMarkedCurveFamily T 0 3),
      ∃ Y : Over T, Nonempty ((actualStableMarkedIsomorphismFppfSheaf A B).obj.RepresentableBy Y) ∧
        IsProper Y.hom ∧ IsFinite Y.hom ∧ FormallyUnramified Y.hom) ∧
    (∀ {T : Scheme.{0}} (z : T ⟶ ground) (A : StableMarkedCurveFamily T 0 3),
      ∃ Y : Over (pullback z (𝟙 ground)),
        Nonempty ((actualStableChartComparison z (𝟙 ground) A
          actualStableTrinionChart).obj.RepresentableBy Y) ∧
        Etale (Y.hom ≫ pullback.fst z (𝟙 ground)) ∧
        Surjective (Y.hom ≫ pullback.fst z (𝟙 ground))) := by
  refine ⟨actualStableComplexMarkedFamily_isStack 0 3 (by decide), ?_, ?_⟩
  · intro T z A B
    refine ⟨Over.mk (𝟙 T), ⟨actualStableTrinionDiagonal z A B⟩, ?_⟩
    change IsProper (𝟙 T) ∧ IsFinite (𝟙 T) ∧ FormallyUnramified (𝟙 T)
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · intro T z A
    obtain ⟨Y, e, h⟩ := actualStableTrinionChartPullback z A
    exact ⟨Y, e, inferInstance, inferInstance⟩

end WP.AlgebraicGeometry.MarkedCurves
