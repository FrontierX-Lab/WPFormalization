import Papers.WP.Proof.AlgebraicGeometry.RelativeCompletedFibreStalk
import Papers.WP.Proof.AlgebraicGeometry.RelativeCompletedNodePresentation
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeNeighbourhoodCompletion

/-! The actual relative completed-local equation at a residue-preserving node of the original scheme fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry AdicCompletion CategoryTheory IsLocalRing WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

/-- A split completed fibre over its original field gives the relative equation `xy=h` in the original completed scheme stalks. -/
theorem relativeSchemeCompletedNodePresentation_of_groundModel {X S : Scheme.{0}}
    (f : X ⟶ S) (x : X) [Flat f] [LocallyOfFiniteType f] [IsNoetherianRing (S.presheaf.stalk (f x))]
    (model :
      let F := (f.fiber (f x)).presheaf.stalk (f.asFiber x)
      ∃ E : SplitNodeFormalRing (S.residueField (f x)) ≃+* AdicCompletion (maximalIdeal F) F,
        ∀ a : S.residueField (f x),
          E (Ideal.Quotient.mk _ (MvPowerSeries.C a)) =
            groundCompletedStalkScalar (f.fiberToSpecResidueField (f x)) (f.asFiber x) a) :
    let R := S.presheaf.stalk (f x)
    let Q := X.presheaf.stalk x
    let Rc := AdicCompletion (maximalIdeal R) R
    let Qc := AdicCompletion (maximalIdeal Q) Q
    let g := (f.stalkMap x).hom
    let G := adicCompletionMap_of_map_le g (maximalIdeal R) (maximalIdeal Q) (map_maximalIdeal_le g)
    letI : Algebra Rc Qc := G.toAlgebra
    ∃ h ∈ maximalIdeal Rc, Nonempty ((MvPowerSeries (Fin 2) Rc ⧸
      Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1 - MvPowerSeries.C h}) ≃ₐ[Rc] Qc) := by
  intro R Q Rc Qc g G
  let : Algebra R Q := g.toAlgebra
  let : Algebra.EssFiniteType R Q := RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap f x)
  let : IsNoetherianRing Q := Algebra.EssFiniteType.isNoetherianRing R Q
  let : Algebra Rc Qc := G.toAlgebra
  let p := f.fiberToSpecResidueField (f x)
  let z := f.asFiber x
  let F := (f.fiber (f x)).presheaf.stalk z
  let Fc := AdicCompletion (maximalIdeal F) F
  let j := (relativeFibreStalkMap f x).hom
  let J := (maximalIdeal Rc).map G
  let : Algebra R Qc := ((algebraMap Q Qc).comp g).toAlgebra
  let : Algebra R Fc := ((algebraMap F Fc).comp (j.comp g)).toAlgebra
  obtain ⟨eF, hF⟩ := model
  let eQ := relativeCompletedFibreStalkEquiv f x
  let E : SplitNodeFormalRing (ResidueField R) ≃+* Qc ⧸ J := eF.trans eQ.toRingEquiv.symm
  have hfibre : (groundStalkScalar p z).comp (residue R) = j.comp g :=
    (congrArg CommRingCat.Hom.hom (relativeFibreStalkMap_factors f x)).symm
  have hcoeff (r : R) : E (Ideal.Quotient.mk _ (MvPowerSeries.C (residue R r))) =
      Ideal.Quotient.mk J (G (algebraMap R Rc r)) := by
    apply eQ.injective
    change eQ (eQ.symm (eF (Ideal.Quotient.mk _ (MvPowerSeries.C (residue R r))))) =
      eQ (Ideal.Quotient.mk J (G (algebraMap R Rc r)))
    rw [AlgEquiv.apply_symm_apply]
    have hK : eF (Ideal.Quotient.mk _ (MvPowerSeries.C (residue R r))) =
        groundCompletedStalkScalar p z (residue R r) := by
      exact hF (residue R r)
    have hR : eQ (Ideal.Quotient.mk J (algebraMap Q Qc (g r))) = algebraMap F Fc (j (g r)) :=
      eQ.commutes r
    have hG : G (algebraMap R Rc r) = algebraMap Q Qc (g r) :=
      RingHom.congr_fun (adicCompletionMap_of_map_le_comp_algebraMap g _ _ _) r
    rw [hK, hG, hR]
    change algebraMap F Fc (((groundStalkScalar p z).comp (residue R)) r) = _
    rw [hfibre]
    rfl
  exact relativeCompletedNodePresentation_of_originalFibre g (Flat.stalkMap f x)
    (LocallyOfFiniteType.stalkMap f x) E hcoeff

/-- The original residue-preserving fibre chart gives the relative equation `xy=h` in the actual completed local rings. -/
theorem relativeSchemeCompletedNodePresentation_of_residuePreservingChart {X S : Scheme.{0}}
    (f : X ⟶ S) (x : X) [Flat f] [LocallyOfFiniteType f] [IsNoetherianRing (S.presheaf.stalk (f x))]
    (c : NodeNeighbourhood (f.fiberToSpecResidueField (f x)) (f.asFiber x))
    (hCurve : Function.Surjective (ResidueField.map (c.toCurve.stalkMap c.point).hom))
    (hNode : Function.Surjective (ResidueField.map (c.toNode.stalkMap c.point).hom)) :
    let R := S.presheaf.stalk (f x)
    let Q := X.presheaf.stalk x
    let Rc := AdicCompletion (maximalIdeal R) R
    let Qc := AdicCompletion (maximalIdeal Q) Q
    let g := (f.stalkMap x).hom
    let G := adicCompletionMap_of_map_le g (maximalIdeal R) (maximalIdeal Q) (map_maximalIdeal_le g)
    letI : Algebra Rc Qc := G.toAlgebra
    ∃ h ∈ maximalIdeal Rc, Nonempty ((MvPowerSeries (Fin 2) Rc ⧸
      Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1 - MvPowerSeries.C h}) ≃ₐ[Rc] Qc) := by
  let : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
    MorphismProperty.pullback_snd _ _ (show LocallyOfFiniteType f from inferInstance)
  let F := (f.fiber (f x)).presheaf.stalk (f.asFiber x)
  let Fc := AdicCompletion (maximalIdeal F) F
  let : Algebra (ResidueField (S.presheaf.stalk (f x))) Fc :=
    (groundCompletedStalkScalar (f.fiberToSpecResidueField (f x)) (f.asFiber x)).toAlgebra
  obtain ⟨E⟩ := nodeNeighbourhood_completedStalkModel c hCurve hNode
  exact relativeSchemeCompletedNodePresentation_of_groundModel f x ⟨E.toRingEquiv, fun a => E.commutes a⟩

end WP.AlgebraicGeometry
