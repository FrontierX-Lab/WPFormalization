import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroCurveFromCartierPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroClosedComponentH1
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionComponentStabilityFromClosedLines

/-! The genuine finite marked-automorphism condition on an actual stable
genus-zero family with three ordered marks implies component stability.
Over locally Noetherian bases the original relative trinion is terminal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.RelativeP1 WP.Geometry.ComponentStability WP.Geometry.Prestable
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev actualComponentIdeal {X : Scheme.{0}} (Z : Set X)
    (hZ : Z ∈ irreducibleComponents X) : X.IdealSheafData :=
  vanishingIdeal (⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩ : Closeds X)

/-- An original reduced irreducible component of a genus-zero prestable
fibre over an algebraically closed field is a closed projective line. -/
theorem actualGenusZero_closedComponent_exists_line {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [IsReduced X] (q : X ⟶ Spec (CommRingCat.of K))
    (F : PrestableFieldFibre q 0) (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    ∃ j : projectiveLine K ⟶ X, IsClosedImmersion j ∧
      j ≫ q = lineStructureMorphism K ∧ Set.range j = Z := by
  let I := actualComponentIdeal Z hZ
  let A := I.subscheme
  let i : A ⟶ X := I.subschemeι
  let p := i ≫ q
  have hRange : Set.range i = Z := I.range_subschemeι
  have hComp : Set.range i ∈ irreducibleComponents X := hRange.symm ▸ hZ
  let : IsReduced A := vanishingIdeal_subscheme_isReduced _
  let : IsIntegral A := actualReducedClosedComponent_isIntegral i hComp
  let : IsProper q := F.proper
  let : IsProper p := inferInstanceAs (IsProper (i ≫ q))
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  obtain ⟨U, hU, s, t, hs, _, hKer⟩ :=
    actualNodal_closedComponent_exists_principalRationalPoint q F.nodal i hComp
  have hH : letI := structureHasExt A; Subsingleton ((structureAb A).H 1) :=
    actualGenusZero_irreducibleComponent_nativeH1_zero q F Z hZ
  have hDim := actualNodal_closedComponent_dimension_eq_one q F.nodal i hComp
  obtain ⟨e, he⟩ := exists_actualGenusZeroCurve_projectiveLineIso_of_cartierPoint
    p hDim hH U hU s hs t hKer
  let j := e.inv ≫ i
  refine ⟨j, inferInstanceAs (IsClosedImmersion (e.inv ≫ i)), ?_, ?_⟩
  · change (e.inv ≫ i) ≫ q = _
    rw [Category.assoc, ← show p = i ≫ q from rfl, ← he, e.inv_hom_id_assoc]
  · change Set.range (i ∘ e.inv) = Z
    rw [Set.range_comp, Scheme.Hom.surjective e.inv |>.range_eq, Set.image_univ, hRange]

/-- Every original stable genus-zero family with three ordered marks
satisfies the geometric component condition on every field-valued fibre. -/
theorem actualStableTrinion_geometricComponentStable {S : Scheme.{0}}
    (y : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 0 3) :
    GeometricComponentStable F.prestable := by
  apply actualTrinion_geometricComponentStable_of_closedGeometricLines y F
  intro K _ _ w Z hZ
  let p := pullback.snd F.prestable.projection w
  let G := F.prestable.geometricFibres K w
  let : GeometricallyReduced F.prestable.projection := F.prestable.reduced
  let : IsReduced (pullback F.prestable.projection w) :=
    GeometricallyReduced.geometrically_isReduced w _ _ (IsPullback.of_hasPullback _ _)
  exact actualGenusZero_closedComponent_exists_line p G Z hZ

/-- Every actual stable trinion over a locally Noetherian complex base has
a unique ordered marked isomorphism to the genuine relative trinion. -/
@[instance_reducible] def actualStableTrinionLocallyNoetherianMarkedIso_unique
    {S : Scheme.{0}} [IsLocallyNoetherian S] (y : S ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S 0 3) :
    Unique (MarkedFamilyIso F.prestable.projection (pullback.snd (lineStructureMorphism ℂ) y)
      F.prestable.marks (originalRelativeMark ℂ y)) :=
  actualLocallyNoetherianTrinionMarkedIso_unique
    ⟨F.prestable, actualStableTrinion_geometricComponentStable y F⟩ ℂ y

/-- The genuine original relative trinion is terminal in the entire
actual stable marked groupoid over a locally Noetherian complex scheme. -/
def actualStableTrinionLocallyNoetherian_isTerminal {S : Scheme.{0}} [IsLocallyNoetherian S]
    (y : S ⟶ Spec (CommRingCat.of ℂ)) : IsTerminal (originalRelativeTrinionStableFamily y) := by
  apply IsTerminal.ofUniqueHom
    (fun F => (actualStableTrinionLocallyNoetherianMarkedIso_unique y F).default)
  intro F a
  exact (actualStableTrinionLocallyNoetherianMarkedIso_unique y F).uniq a

end WP.AlgebraicGeometry.MarkedCurves
