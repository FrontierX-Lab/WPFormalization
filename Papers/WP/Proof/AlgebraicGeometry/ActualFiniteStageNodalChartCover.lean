import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageFlatChartCover
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalPointwiseEtale
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalReducedFieldCurves
import Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-! An actual finite étale chart cover descends nodality of the same
proper model on all its field-valued fibres, including the original base
field and arbitrary geometric extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- All field-valued fibres of a morphism have the actual nodal or smooth
local model on their original schemes. -/
def HasActualNodalFieldFibres {X S : Scheme.{0}} (p : X ⟶ S) : Prop :=
  ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S),
    AtWorstNodal (pullback.snd p y)

/-- The original field-fibre nodality persists under actual base change. -/
theorem actualNodalFieldFibres_pullback_fst {X S T : Scheme.{0}} (p : X ⟶ S) (u : T ⟶ S)
    (h : HasActualNodalFieldFibres p) :
    HasActualNodalFieldFibres (pullback.fst u p) := by
  intro K _ y
  let P := (IsPullback.of_hasPullback (pullback.fst u p) y).paste_horiz
    (IsPullback.of_hasPullback u p).flip
  exact atWorstNodal_transport P.isoPullback.symm _ P.isoPullback_inv_snd (h K (y ≫ u))

/-- Geometric reducedness follows from the literal nodal field charts. -/
theorem geometricallyReduced_of_actualNodalFieldFibres {X S : Scheme.{0}} (p : X ⟶ S)
    (h : HasActualNodalFieldFibres p) : GeometricallyReduced p :=
  ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr
    (fun K _ y ↦ atWorstNodal_isReduced _ (h K y))⟩

private theorem actualNodalFieldFibres_of_isPullback {P X T S : Scheme.{0}}
    (fst : P ⟶ T) (snd : P ⟶ X) (u : T ⟶ S) (p : X ⟶ S)
    (H : IsPullback fst snd u p) (h : HasActualNodalFieldFibres p) :
    HasActualNodalFieldFibres fst := by
  intro K _ y
  let φ := asIso (pullback.map fst y (pullback.fst u p) y H.isoPullback.hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using H.isoPullback_hom_fst.symm) (by simp))
  have hφ : φ.hom ≫ pullback.snd (pullback.fst u p) y = pullback.snd fst y := by
    simp [φ, pullback.map]
  exact atWorstNodal_transport φ.symm _
    ((congrArg (φ.inv ≫ ·) hφ.symm).trans (Iso.inv_hom_id_assoc φ _))
    ((actualNodalFieldFibres_pullback_fst p u h) K y)

variable {I J : Type} [Category.{0} I] [IsCofiltered I]

set_option maxHeartbeats 1700000 in
-- The proof checks the literal source chart comparison and both field-fibre projections.
/-- If the actual étale charts carry nodal flat structural maps,
a finite common scalar refinement of the originally chosen model is
flat and has nodal field fibres over the entire finite stage. -/
theorem exists_actualFiniteStageFlatNodal_of_etaleChartCover
    {S X : Scheme.{0}} (p : X ⟶ S)
    (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
    (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q) (hc : IsLimit c)
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i, CompactSpace ↥(pullback (t.app i) p)]
    [LocallyOfFinitePresentation p]
    (i : I) (Z : J → Scheme.{0}) (g : ∀ l, Z l ⟶ pullback (t.app i) p)
    (hEtale : ∀ l, Etale (g l)) (hFlat : ∀ l, Flat (g l ≫ pullback.fst (t.app i) p))
    (hNodal : ∀ l, HasActualNodalFieldFibres (g l ≫ pullback.fst (t.app i) p))
    (hCover : ∀ x : ↥(pullback q p), ∃ l,
      (actualBaseChangedAffineTransitionCone D t p c q hq).π.app i x ∈ Set.range (g l)) :
    ∃ k : I, Flat (pullback.fst (t.app k) p) ∧ HasActualNodalFieldFibres (pullback.fst (t.app k) p) := by
  let F := actualBaseChangedAffineTransitionDiagram D t p
  let c' := actualBaseChangedAffineTransitionCone D t p c q hq
  let hc' := actualBaseChangedAffineTransitionCone_isLimit D t p c q hq hc
  have _ {i j : I} (u : i ⟶ j) : IsAffineHom (F.map u) := inferInstanceAs
    (IsAffineHom ((actualBaseChangedAffineTransitionDiagram D t p).map u))
  have _ (i : I) : CompactSpace ↥(F.obj i) := inferInstanceAs (CompactSpace ↥(pullback (t.app i) p))
  have hOpen (l : J) : IsOpenMap (g l) := by
    let _ : Etale (g l) := hEtale l
    exact (g l).isOpenMap
  obtain ⟨k, v, hv⟩ :=
    exists_actualFiniteStageJointlySurjectiveOpenCharts F c' hc' i Z g hOpen hCover
  let p' := pullback.fst (t.app k) p
  let _ : LocallyOfFinitePresentation p' := MorphismProperty.pullback_fst _ _ inferInstance
  have hLocal (x : F.obj k) : ∃ (T : Scheme.{0}) (j : T ⟶ F.obj k) (y : T),
      j y = x ∧ Etale j ∧ Flat (j ≫ p') ∧ HasActualNodalFieldFibres (j ≫ p') := by
    obtain ⟨l, y, hy⟩ := hv x
    let G := F.map v
    let j := pullback.fst G (g l)
    let _ : Etale (g l) := hEtale l
    let _ : Etale j := MorphismProperty.pullback_fst _ _ inferInstance
    let H := IsPullback.of_hasPullback G (g l)
    let A := actualBaseChangedAffineTransitionDiagram_map_isPullback D t p v
    let P := H.flip.paste_vert A
    exact ⟨_, j, y, hy, inferInstance, MorphismProperty.of_isPullback (P := @Flat) P (hFlat l),
      actualNodalFieldFibres_of_isPullback _ _ _ _ P.flip (hNodal l)⟩
  refine ⟨k, WP.AlgebraicGeometry.actualFlat_of_pointwiseFlatCharts p' ?_, ?_⟩
  · intro x
    obtain ⟨T, j, y, hx, hEt, hF, _⟩ := hLocal x
    let _ : Etale j := hEt
    exact ⟨T, j, y, hx, inferInstance, hF⟩
  · intro L _ y
    apply actualNodalFieldFibres_of_pointwiseEtaleCharts p' _ L y
    intro x
    obtain ⟨T, j, y, hx, hEt, _, hN⟩ := hLocal x
    exact ⟨T, j, y, hx, hEt, hN⟩

end WP.AlgebraicGeometry.MarkedCurves
