import Papers.WP.Proof.AlgebraicGeometry.ActualScalarPullback

/-! Actual charts, overlaps, and their transition maps over one base can be
extended by scalars without changing the literal fibre-product comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

universe u

/-- The schemes and morphisms of an open atlas prior to checking its triple
compatibility. Every map has its original base morphism. -/
structure ActualAtlasSpans (S : Scheme.{u}) (J : Type u) where
  chart : J → Scheme.{u}
  overlap : J → J → Scheme.{u}
  chartBase : ∀ i, chart i ⟶ S
  overlapBase : ∀ i j, overlap i j ⟶ S
  inclusion : ∀ i j, overlap i j ⟶ chart i
  inclusion_ground : ∀ i j, inclusion i j ≫ chartBase i = overlapBase i j
  inclusion_open : ∀ i j, IsOpenImmersion (inclusion i j)
  transition : ∀ i j, overlap i j ⟶ overlap j i
  transition_ground : ∀ i j, transition i j ≫ overlapBase j i = overlapBase i j

namespace ActualAtlasSpans

variable {S T : Scheme.{u}} {J : Type u} (P : ActualAtlasSpans S J)

attribute [instance] inclusion_open
attribute [reassoc (attr := simp)] inclusion_ground transition_ground

/-- The actual double intersection of the two open overlaps in one chart. -/
abbrev triple (i j k : J) := pullback (P.inclusion i j) (P.inclusion i k)

/-- The structure map of the actual triple intersection to the common base. -/
def tripleBase (i j k : J) : P.triple i j k ⟶ S :=
  pullback.fst (P.inclusion i j) (P.inclusion i k) ≫ P.overlapBase i j

theorem tripleBase_eq_snd (i j k : J) :
    P.tripleBase i j k = pullback.snd (P.inclusion i j) (P.inclusion i k) ≫ P.overlapBase i k := by
  rw [tripleBase, ← P.inclusion_ground i j, ← P.inclusion_ground i k, pullback.condition_assoc]

theorem tripleBase_eq_chart (i j k : J) :
    P.tripleBase i j k =
      pullback.fst (P.inclusion i j) (P.inclusion i k) ≫ P.inclusion i j ≫ P.chartBase i := by
  rw [tripleBase, inclusion_ground]

/-- Extend the actual charts, overlaps, and transition maps by scalars. -/
def baseChange (s : T ⟶ S) : ActualAtlasSpans T J where
  chart i := pullback s (P.chartBase i)
  overlap i j := pullback s (P.overlapBase i j)
  chartBase i := pullback.fst s (P.chartBase i)
  overlapBase i j := pullback.fst s (P.overlapBase i j)
  inclusion i j := actualScalarChartMap s (P.chartBase i) (P.overlapBase i j)
    (P.inclusion i j) (P.inclusion_ground i j)
  inclusion_ground _ _ := actualScalarChartMap_fst _ _ _ _ _
  inclusion_open _ _ :=
    MorphismProperty.of_isPullback (actualScalarChartMap_isPullback _ _ _ _ _).flip inferInstance
  transition i j := actualScalarChartMap s (P.overlapBase j i) (P.overlapBase i j)
    (P.transition i j) (P.transition_ground i j)
  transition_ground _ _ := actualScalarChartMap_fst _ _ _ _ _

variable (s : T ⟶ S)

private theorem baseChangeTriple_isPullback (i j k : J) :
    IsPullback
      (actualScalarChartMap s (P.overlapBase i j) (P.tripleBase i j k) (pullback.fst _ _) rfl)
      (actualScalarChartMap s (P.overlapBase i k) (P.tripleBase i j k) (pullback.snd _ _)
        (P.tripleBase_eq_snd i j k).symm)
      ((P.baseChange s).inclusion i j) ((P.baseChange s).inclusion i k) :=
  actualScalarPullback_isPullback s (P.chartBase i) (P.overlapBase i j)
    (P.overlapBase i k) (P.tripleBase i j k)
    (IsPullback.of_hasPullback (P.inclusion i j) (P.inclusion i k))
    (P.inclusion_ground i j) (P.inclusion_ground i k) rfl (P.tripleBase_eq_snd i j k).symm

/-- The actual triple of two scalar-extended overlap maps is the scalar
extension of the original triple. -/
def baseChangeTripleIso (i j k : J) :
    pullback s (P.tripleBase i j k) ≅ (P.baseChange s).triple i j k :=
  (P.baseChangeTriple_isPullback s i j k).isoPullback

@[reassoc (attr := simp)]
theorem baseChangeTripleIso_fst (i j k : J) :
    (P.baseChangeTripleIso s i j k).hom ≫ pullback.fst _ _ =
      actualScalarChartMap s (P.overlapBase i j) (P.tripleBase i j k) (pullback.fst _ _) rfl :=
  (P.baseChangeTriple_isPullback s i j k).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem baseChangeTripleIso_snd (i j k : J) :
    (P.baseChangeTripleIso s i j k).hom ≫ pullback.snd _ _ =
      actualScalarChartMap s (P.overlapBase i k) (P.tripleBase i j k) (pullback.snd _ _)
        (P.tripleBase_eq_snd i j k).symm :=
  (P.baseChangeTriple_isPullback s i j k).isoPullback_hom_snd

@[reassoc (attr := simp)]
theorem baseChangeTripleIso_ground (i j k : J) :
    (P.baseChangeTripleIso s i j k).hom ≫ (P.baseChange s).tripleBase i j k =
      pullback.fst s (P.tripleBase i j k) := by
  change (P.baseChangeTripleIso s i j k).hom ≫ pullback.fst _ _ ≫
    (P.baseChange s).overlapBase i j = _
  rw [baseChangeTripleIso_fst_assoc]
  exact actualScalarChartMap_fst _ _ _ _ _

end ActualAtlasSpans

end WP.AlgebraicGeometry.MarkedCurves
