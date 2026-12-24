import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalIsomorphismTest
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableOpenChart

/-! The actual unmarked stability locus is open and represents stable tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev c := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev p := F.prestable.projection
private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev unmark {T : Scheme.{0}} (G : StableMarkedCurveFamily T g 1) :=
  actualPointedPrestableForgetLast (n := 0) G.prestable
private abbrev empty {T Y : Scheme.{0}} (_ : Y ⟶ T) : Fin 0 → (T ⟶ Y) := Fin.elim0

private theorem chart_square {T : Scheme.{0}} (y : T ⟶ S) :
    IsPullback (pullback.fst (p F) y) (actualForgetOnlyMarkPulledComparison s F h y)
      (c s F h) (pullback.fst (q s F h) y) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback (q s F h) y)
  rw [actualForgetOnlyMarkPulledComparison, pullback.lift_snd,
    actualForgetOnlyMarkCanonicalAffineGluedComparison_over]
  exact IsPullback.of_hasPullback (p F) y

set_option maxRecDepth 5600 in
set_option maxHeartbeats 3400000 in
-- Both sides are evaluated on the twice-pulled original projection.
private theorem stable_test {T : Scheme.{0}} [IsLocallyNoetherian T] (y : T ⟶ S)
    (hc : IsIso (actualForgetOnlyMarkPulledComparison s F h y)) :
    HasFiniteGeometricAutomorphisms (unmark (cartesianStableFamily F y)) := by
  intro K _ _ f
  let G := unmark (cartesianStableFamily F y)
  let r := pullback.snd G.projection f
  have ht : fibreMarks G f = empty r := funext fun i => Fin.elim0 i
  change Finite (MarkedFamilyIso r r (fibreMarks G f) (fibreMarks G f))
  rw [ht]
  exact (actualForgetOnlyMarkPulledComparison_isIso_iff s F h y).mp hc K f

include s h in
set_option maxRecDepth 6400 in
set_option maxHeartbeats 9500000 in
-- Glue the chartwise neighbourhoods using both original Cartesian squares.
/-- The fieldwise locus uses all algebraically closed tests and the actual unmarked curve. -/
theorem actualForgetOnlyMarkStableLocus_isOpen :
    IsOpen (actualForgetOnlyMarkStableLocus F) := by
  apply actualForgetOnlyMarkStableLocus_isOpen_of_tests F
  intro x hx
  obtain ⟨U, hU, hxu, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let i : S.affineOpens := ⟨U, hU⟩
  let a := stableAffineOpenBase i
  have hr : x ∈ Set.range a := by
    change x ∈ Set.range i.property.fromSpec
    rw [i.property.range_fromSpec]
    exact hxu
  obtain ⟨t, et⟩ := hr
  let _ : IsNoetherianRing Γ(S, i.val) := IsLocallyNoetherian.component_noetherian i
  let _ : Algebra ℂ Γ(S, i.val) := (openGroundConstants s i.val).hom.toAlgebra
  let B := stableFamilyAffineOpen F i
  let D := actualStableCanonicalFiniteFrames_arbitraryBase B
  have ht : t ∈ actualForgetOnlyMarkStableLocus B :=
    actualForgetOnlyMarkStableLocus_mem_cartesian F a t (by rw [et]; exact hx)
  have hf : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (f : Spec (CommRingCat.of K) ⟶ Spec Γ(S, i.val)), f (IsLocalRing.closedPoint K) = t →
      let r := pullback.snd B.prestable.projection f
      Finite (MarkedFamilyIso r r (empty r) (empty r)) := by
    intro K _ _ f he
    let G := unmark B
    let r := pullback.snd G.projection f
    have hm : fibreMarks G f = empty r := funext fun j => Fin.elim0 j
    change Finite (MarkedFamilyIso r r (empty r) (empty r))
    rw [← hm]
    exact ht K f he
  obtain ⟨V, htV, hV⟩ :=
    actualForgetOnlyMarkCanonicalImage_isIso_near_unmarkedStable B D h t hf
  let y := V.ι ≫ a
  refine ⟨_, y, inferInstance, ⟨⟨t, htV⟩, et⟩, stable_test s F h y ?_⟩
  exact actualIsIso_of_cartesianChartRestrict
    (actualForgetOnlyMarkCanonicalAffineGluedComparison_cartesian s F h i)
    (actualForgetOnlyMarkCanonicalAffineGlued_cartesian s F h i) V hV (chart_square s F h y)

/-- The open is defined on the original base without a separate openness hypothesis. -/
def actualForgetOnlyMarkStableOpen : S.Opens :=
  ⟨actualForgetOnlyMarkStableLocus F, actualForgetOnlyMarkStableLocus_isOpen s F h⟩

/-- The unmarked original family, without contraction, on the entire stable open. -/
def actualForgetOnlyMarkStableOpenFamily :
    StableMarkedCurveFamily (actualForgetOnlyMarkStableOpen s F h).toScheme g 0 :=
  actualForgetOnlyMarkStableFamily_of_range F (actualForgetOnlyMarkStableOpen s F h).ι (by
    rintro _ ⟨z, rfl⟩
    exact z.prop)

/-- It represents stable tests, including tests with nonreduced source. -/
def actualForgetOnlyMarkStableOpenEquiv (T : Scheme.{0}) :
    (T ⟶ (actualForgetOnlyMarkStableOpen s F h).toScheme) ≃
      {y : T ⟶ S // HasFiniteGeometricAutomorphisms (unmark (cartesianStableFamily F y))} :=
  actualForgetOnlyMarkStableLocus_testEquiv F (actualForgetOnlyMarkStableLocus_isOpen s F h)

private abbrev pulled {T : Scheme.{0}} (y : T ⟶ S) :=
  actualForgetOnlyMarkPulledComparison s F h y

private theorem iso_precomp {T W : Scheme.{0}} (y : T ⟶ S) (u : W ⟶ T)
    (hc : IsIso (pulled s F h y)) : IsIso (pulled s F h (u ≫ y)) := by
  let l := pullback.fst (q s F h) (u ≫ y)
  let b := pullback.snd (q s F h) (u ≫ y)
  have hcomp : l ≫ q s F h = (b ≫ u) ≫ y := by
    rw [Category.assoc]
    exact pullback.condition
  let k := pullback.lift l (b ≫ u) hcomp
  have H : IsPullback (pulled s F h (u ≫ y)) (pullback.fst (p F) (u ≫ y))
      (k ≫ pullback.fst (q s F h) y) (c s F h) := by
    rw [show k ≫ pullback.fst (q s F h) y = l from pullback.lift_fst _ _ _]
    exact (chart_square s F h (u ≫ y)).flip
  have K := H.of_bot' (chart_square s F h y).flip
  exact MorphismProperty.of_isPullback (P := .isomorphisms Scheme) K.flip hc

set_option maxRecDepth 5600 in
set_option maxHeartbeats 3200000 in
-- Remove the empty marking on the twice-pulled family.
private theorem iso_on_open :
    IsIso (pulled s F h (actualForgetOnlyMarkStableOpen s F h).ι) := by
  let V := actualForgetOnlyMarkStableOpen s F h
  apply (actualForgetOnlyMarkPulledComparison_isIso_iff s F h V.ι).mpr
  intro K _ _ f
  let G := unmark (cartesianStableFamily F V.ι)
  let r := pullback.snd G.projection f
  have ht : fibreMarks G f = empty r := funext fun i => Fin.elim0 i
  change Finite (MarkedFamilyIso r r (empty r) (empty r))
  rw [← ht]
  exact (actualForgetOnlyMarkStableOpenFamily s F h).stable K f

/-- The same open also represents invertibility of the original contraction for every
test scheme. Only the original base needs to be locally Noetherian. -/
theorem actualForgetOnlyMarkPulledComparison_isIso_iff_range {T : Scheme.{0}} (y : T ⟶ S) :
    IsIso (actualForgetOnlyMarkPulledComparison s F h y) ↔
      Set.range y ⊆ actualForgetOnlyMarkStableLocus F := by
  constructor
  · intro hc z hz
    obtain ⟨t, rfl⟩ := hz
    let u := T.fromSpecResidueField t
    have he := stable_test s F h (u ≫ y) (iso_precomp s F h y u hc)
    apply (actualForgetOnlyMark_geometricAutomorphisms_iff_range F (u ≫ y)).mp he
    let w := IsLocalRing.closedPoint (T.residueField t)
    exact ⟨w, congrArg y (T.fromSpecResidueField_apply t w)⟩
  · intro hy
    let V := actualForgetOnlyMarkStableOpen s F h
    have hr : Set.range y ⊆ Set.range V.ι := by
      rintro _ ⟨t, rfl⟩
      exact ⟨⟨y t, hy ⟨t, rfl⟩⟩, rfl⟩
    let u := IsOpenImmersion.lift V.ι y hr
    have hu : u ≫ V.ι = y := IsOpenImmersion.lift_fac _ _ _
    have H := iso_precomp s F h V.ι u (iso_on_open s F h)
    rw [hu] at H
    exact H

end WP.AlgebraicGeometry.MarkedCurves
