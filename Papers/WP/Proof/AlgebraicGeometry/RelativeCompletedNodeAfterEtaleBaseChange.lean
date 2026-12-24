import Papers.WP.Proof.AlgebraicGeometry.RelativeCompletedFibreGroundChange
import Papers.WP.Proof.AlgebraicGeometry.RelativeFibreResidueBaseChange
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodalChartResidueFiniteSeparable
import Papers.WP.Proof.AlgebraicGeometry.RelativeResiduePreservingNodeChart
import Papers.WP.Proof.AlgebraicGeometry.RelativeSchemeCompletedNodePresentation
import Papers.WP.Proof.AlgebraicGeometry.RelativeSchemeResidueEtaleLift

/-! A genuine nodal fibre gives the original relative completed-local equation after an actual étale base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry AdicCompletion CategoryTheory CategoryTheory.Limits IsLocalRing
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

/-- The binary nodal equation in the original completed local rings at a point. -/
abbrev RelativeCompletedNodeAt {X S : Scheme.{0}} (f : X ⟶ S) (x : X)
    [IsNoetherianRing (S.presheaf.stalk (f x))] : Prop :=
  let R := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let Rc := AdicCompletion (maximalIdeal R) R
  let Bc := AdicCompletion (maximalIdeal B) B
  let g := (f.stalkMap x).hom
  let G := adicCompletionMap_of_map_le g (maximalIdeal R) (maximalIdeal B) (map_maximalIdeal_le g)
  letI : Algebra Rc Bc := G.toAlgebra
  ∃ h ∈ maximalIdeal Rc, Nonempty ((MvPowerSeries (Fin 2) Rc ⧸
    Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1 - MvPowerSeries.C h}) ≃ₐ[Rc] Bc)

private theorem completedNodeAt_of_fibrePoint {X S : Scheme.{0}} (f : X ⟶ S) (x : X) [Flat f]
    [LocallyOfFiniteType f] [IsNoetherianRing (S.presheaf.stalk (f x))]
    (s : S) (hs : f x = s) (y : f.fiber s) (hy : f.fiberι s y = x)
    (hModel : let F := (f.fiber s).presheaf.stalk y
      ∃ E : SplitNodeFormalRing (S.residueField s) ≃+* AdicCompletion (maximalIdeal F) F,
        ∀ a : S.residueField s,
          E (Ideal.Quotient.mk _ (MvPowerSeries.C a)) =
            groundCompletedStalkScalar (f.fiberToSpecResidueField s) y a) : RelativeCompletedNodeAt f x := by
  subst s
  have hy' : y = f.asFiber x := (f.fiberι (f x)).isEmbedding.injective
    (hy.trans (f.fiberι_asFiber x).symm)
  subst y
  exact relativeSchemeCompletedNodePresentation_of_groundModel f x hModel

/-- The original nodal field-fibre chart yields an étale base change and an actual point above the original point with the binary completed-local presentation. -/
theorem relativeCompletedNodeAfterEtaleBaseChange {X S : Scheme.{0}} (f : X ⟶ S) (x : X)
    [Flat f] [LocallyOfFiniteType f] [IsLocallyNoetherian S]
    (c : NodeNeighbourhood (f.fiberToSpecResidueField (f x)) (f.asFiber x)) :
    ∃ (V : Scheme.{0}) (j : V ⟶ S) (x' : ↥(pullback f j)) (hEt : Etale j),
      letI := hEt
      letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian j
      pullback.fst f j x' = x ∧ RelativeCompletedNodeAt (pullback.snd f j) x' := by
  let s := f x
  let q := f.fiberToSpecResidueField s
  let L := c.U.residueField c.point
  let a := Spec.map (CommRingCat.ofHom (nodeChartResidueGround c))
  let Y := pullback q a
  let p := pullback.snd q a
  let : Algebra (S.residueField s) L := (nodeChartResidueGround c).toAlgebra
  obtain ⟨hFin, hSep⟩ := nodeChartResidueGround_finiteSeparable c
  let : Module.Finite (S.residueField s) L := hFin
  let : Algebra.IsSeparable (S.residueField s) L := hSep
  obtain ⟨V, j, r, hEt, hPull⟩ := finiteSeparableSchemeResidueEtaleLift s L
  let : Etale j := hEt
  have hr : r ≫ j = a ≫ S.fromSpecResidueField s := hPull.w
  let : SurjectiveOnStalks r := MorphismProperty.of_isPullback hPull.flip
    (show SurjectiveOnStalks (S.fromSpecResidueField s) from inferInstance)
  let s' := r (closedPoint L)
  let f' := pullback.snd f j
  obtain ⟨e, heGround, heLeft⟩ := relativeFibreResidueBaseChange f s j a r hr
  obtain ⟨y, hy, d, hCurve, hNode⟩ := nodeNeighbourhood_residueFieldPullback_residuePreserving c
  let : LocallyOfFiniteType q := MorphismProperty.pullback_snd _ _ (show LocallyOfFiniteType f from inferInstance)
  let : LocallyOfFiniteType p := MorphismProperty.pullback_snd _ _ (show LocallyOfFiniteType q from inferInstance)
  have hY := nodeNeighbourhood_completedStalkModel d hCurve hNode
  let q' := f'.fiberToSpecResidueField s'
  let y' := e.hom y
  let : LocallyOfFiniteType q' := MorphismProperty.pullback_snd _ _ (show LocallyOfFiniteType f' from inferInstance)
  let : IsLocallyNoetherian (f'.fiber s') := LocallyOfFiniteType.isLocallyNoetherian q'
  have hY' := splitNodeCompletedStalkModel_changeGround p q' e (residueFieldPointEquiv r) y heGround hY
  let x' := f'.fiberι s' y'
  have hs' : f' x' = s' := by
    change f' (f'.fiberι s' y') = s'
    rw [← Scheme.Hom.comp_apply, f'.fiber_fac, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hx' : pullback.fst f j x' = x := by
    change (f'.fiberι s' ≫ pullback.fst f j) (e.hom y) = x
    rw [← Scheme.Hom.comp_apply, heLeft, Scheme.Hom.comp_apply, hy, Scheme.Hom.fiberι_asFiber]
  let : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian j
  let : Algebra (ResidueField (V.presheaf.stalk s'))
      (AdicCompletion (maximalIdeal ((f'.fiber s').presheaf.stalk (e.hom y)))
        ((f'.fiber s').presheaf.stalk (e.hom y))) := (groundCompletedStalkScalar q' y').toAlgebra
  change Nonempty (SplitNodeFormalRing (ResidueField (V.presheaf.stalk s')) ≃ₐ[ResidueField (V.presheaf.stalk s')]
    AdicCompletion (maximalIdeal ((f'.fiber s').presheaf.stalk (e.hom y)))
      ((f'.fiber s').presheaf.stalk (e.hom y))) at hY'
  obtain ⟨E⟩ := hY'
  exact ⟨V, j, x', hEt, hx',
    completedNodeAt_of_fibrePoint f' x' s' hs' y' rfl ⟨E.toRingEquiv, fun c => E.commutes c⟩⟩

end WP.AlgebraicGeometry
