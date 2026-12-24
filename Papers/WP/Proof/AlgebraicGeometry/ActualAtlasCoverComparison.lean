import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasTripleCompatibility

/-! Comparing the actual charts and pairwise intersections with an open
cover transports the genuine triple compatibility from that cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S X : Scheme.{0}} (p : X ⟶ S) (U : X.OpenCover.{0})
  (P : ActualAtlasSpans S U.I₀)

/-- The actual comparison on charts and overlaps with an original open
cover, including the ground map and both projections of each intersection. -/
structure ActualAtlasCoverComparison where
  chartIso : ∀ i, U.X i ≅ P.chart i
  overlapIso : ∀ i j, pullback (U.f i) (U.f j) ≅ P.overlap i j
  chart_ground : ∀ i, (chartIso i).hom ≫ P.chartBase i = U.f i ≫ p
  overlap_left : ∀ i j, (overlapIso i j).hom ≫ P.inclusion i j =
    pullback.fst (U.f i) (U.f j) ≫ (chartIso i).hom
  overlap_right : ∀ i j, (overlapIso i j).hom ≫ P.transition i j ≫ P.inclusion j i =
    pullback.snd (U.f i) (U.f j) ≫ (chartIso j).hom

namespace ActualAtlasCoverComparison

variable {p U P} (H : ActualAtlasCoverComparison p U P)

private abbrev leftProjection (V : X.OpenCover.{0}) (i j : V.I₀) :=
  pullback.fst (V.f i) (V.f j)

private abbrev origTriple (V : X.OpenCover.{0}) (i j k : V.I₀) :=
  pullback (leftProjection V i j) (leftProjection V i k)

theorem overlapIso_ground (i j : U.I₀) :
    (H.overlapIso i j).hom ≫ P.overlapBase i j = leftProjection U i j ≫ U.f i ≫ p := by
  rw [← P.inclusion_ground, ← Category.assoc, H.overlap_left, Category.assoc, H.chart_ground]

theorem overlapIso_transition (i j : U.I₀) :
    (H.overlapIso i j).hom ≫ P.transition i j =
      (pullbackSymmetry (U.f i) (U.f j)).hom ≫ (H.overlapIso j i).hom := by
  apply (cancel_mono (P.inclusion j i)).mp
  rw [Category.assoc, H.overlap_right, Category.assoc, H.overlap_left,
    pullbackSymmetry_hom_comp_fst_assoc]

private theorem tripleIsPullback (i j k : U.I₀) :
    IsPullback (pullback.fst (leftProjection U i j) (leftProjection U i k) ≫ (H.overlapIso i j).hom)
      (pullback.snd (leftProjection U i j) (leftProjection U i k) ≫ (H.overlapIso i k).hom)
      (P.inclusion i j) (P.inclusion i k) :=
  (IsPullback.of_hasPullback (leftProjection U i j) (leftProjection U i k)).of_iso (Iso.refl _)
    (H.overlapIso i j) (H.overlapIso i k) (H.chartIso i)
    (Category.id_comp _).symm (Category.id_comp _).symm
    (H.overlap_left i j).symm (H.overlap_left i k).symm

/-- The exact comparison of the original triple pullback with the atlas
triple pullback. -/
def tripleIso (i j k : U.I₀) : origTriple U i j k ≅ P.triple i j k :=
  (H.tripleIsPullback i j k).isoPullback

@[reassoc]
theorem tripleIso_fst (i j k : U.I₀) :
    (H.tripleIso i j k).hom ≫ pullback.fst (P.inclusion i j) (P.inclusion i k) =
      pullback.fst (leftProjection U i j) (leftProjection U i k) ≫ (H.overlapIso i j).hom :=
  (H.tripleIsPullback i j k).isoPullback_hom_fst

@[reassoc]
theorem tripleIso_snd (i j k : U.I₀) :
    (H.tripleIso i j k).hom ≫ pullback.snd (P.inclusion i j) (P.inclusion i k) =
      pullback.snd (leftProjection U i j) (leftProjection U i k) ≫ (H.overlapIso i k).hom :=
  (H.tripleIsPullback i j k).isoPullback_hom_snd

/-- The transition on the atlas triples is the transition of the original
open cover, transported by the actual pullback isomorphisms. -/
def tripleMap (x : U.I₀ × U.I₀ × U.I₀) :
    P.tripleAt x ⟶ P.tripleAt (ActualAtlasSpans.rotate x) :=
  (H.tripleIso x.1 x.2.1 x.2.2).inv ≫ U.gluedCover.t' x.1 x.2.1 x.2.2 ≫
    (H.tripleIso x.2.1 x.2.2 x.1).hom

theorem tripleMap_fac (i j k : U.I₀) :
    H.tripleMap (i, j, k) ≫ pullback.snd (P.inclusion j k) (P.inclusion j i) =
      pullback.fst (P.inclusion i j) (P.inclusion i k) ≫ P.transition i j := by
  apply (cancel_epi (H.tripleIso i j k).hom).mp
  change (H.tripleIso i j k).hom ≫
    ((H.tripleIso i j k).inv ≫ U.gluedCover.t' i j k ≫ (H.tripleIso j k i).hom) ≫
      pullback.snd (P.inclusion j k) (P.inclusion j i) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc, H.tripleIso_snd,
    H.tripleIso_fst_assoc, H.overlapIso_transition]
  exact U.gluedCover.toGlueData.t_fac_assoc i j k (H.overlapIso j i).hom

theorem tripleMap_ground (i j k : U.I₀) :
    H.tripleMap (i, j, k) ≫ P.tripleBase j k i = P.tripleBase i j k := by
  rw [P.tripleBase_eq_snd j k i, ← Category.assoc, H.tripleMap_fac, Category.assoc,
    P.transition_ground, ActualAtlasSpans.tripleBase]

theorem tripleMap_cocycle (i j k : U.I₀) :
    H.tripleMap (i, j, k) ≫ H.tripleMap (j, k, i) ≫ H.tripleMap (k, i, j) = 𝟙 _ := by
  simp only [tripleMap, Category.assoc, Iso.hom_inv_id_assoc]
  have h₀ : U.gluedCover.t' i j k ≫ U.gluedCover.t' j k i ≫ U.gluedCover.t' k i j =
      𝟙 (origTriple U i j k) := U.gluedCover.toGlueData.cocycle i j k
  have h := congrArg (fun f ↦ (H.tripleIso i j k).inv ≫ f ≫ (H.tripleIso i j k).hom)
    h₀
  simpa only [Category.assoc, Category.id_comp, Iso.inv_hom_id] using h

end ActualAtlasCoverComparison
end WP.AlgebraicGeometry.MarkedCurves
