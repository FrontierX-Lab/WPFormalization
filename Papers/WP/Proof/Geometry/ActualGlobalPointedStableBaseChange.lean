import Papers.WP.Proof.Geometry.ActualGlobalPointedPrestable

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.CurveGenus
namespace WP.Geometry.GlobalStability
open ProjectiveNodeComponents ThreePatchBase GlobalFourMarked Prestable ComponentStability

section Relabel
variable {L : Type} [Field L] {X : Scheme.{0}} {n : ℕ}
    (s : Fin n → (Spec (CommRingCat.of L) ⟶ X)) (π : Equiv.Perm (Fin n))

theorem markedSet_reindex : markedSet (fun j => s (π j)) = markedSet s := by
  ext x
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨π j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨π.symm j, by simpa only [Equiv.apply_symm_apply] using hj⟩

theorem componentSpecialSet_reindex (Z : Set X) (j : projectiveLine L ⟶ X) :
    componentSpecialSet (fun a => s (π a)) Z j = componentSpecialSet s Z j := by
  rw [componentSpecialSet, markedSet_reindex]
  rfl

theorem rationalComponentStable_reindex (q : X ⟶ Spec (CommRingCat.of L))
    (h : RationalComponentStable q s) : RationalComponentStable q (fun j => s (π j)) := by
  intro Z hZ
  obtain ⟨j, hj, hg, hr, hc⟩ := h Z hZ
  refine ⟨j, hj, hg, hr, ?_⟩
  rw [componentSpecialSet_reindex]
  exact hc
end Relabel

variable (K : Type) [Field K] (L : Type) [Field L]
    (y : Spec (CommRingCat.of L) ⟶ projectiveLine K)

theorem geometricFibre_components (Z : Set
    (GeneralFieldFibre.Fibre K L (inducedFieldMap K L y)))
    (hZ : Z ∈ irreducibleComponents
      (GeneralFieldFibre.Fibre K L (inducedFieldMap K L y))) :
    (geometricFibreIso K L y).hom ⁻¹' Z ∈ irreducibleComponents (GlobalFibre K L y) :=
  component_preimage (geometricFibreIso K L y) hZ

theorem geometricFibre_specialSet (Z : Set
    (GeneralFieldFibre.Fibre K L (inducedFieldMap K L y)))
    (j : projectiveLine L ⟶ GlobalFibre K L y) :
    componentSpecialSet (fun a => GeneralMarkedFibre.fieldMark K L
      (inducedFieldMap K L y) (SmoothParameterChanges.labelPermutation (fieldPatch K L y) a))
        Z (j ≫ (geometricFibreIso K L y).hom) =
      componentSpecialSet (fibreMark K L y) ((geometricFibreIso K L y).hom ⁻¹' Z) j :=
  componentSpecialSet_transport L (geometricFibreIso K L y) (fibreMark K L y) _
    (geometricFibreIso_mark K L y) Z j

theorem globalField_componentStable : RationalComponentStable
    (pullback.snd (projection K) y) (fibreMark K L y) := by
  have hg : (geometricFibreIso K L y).inv ≫ pullback.snd (projection K) y =
      GeneralFieldFibre.structureMorphism K L (inducedFieldMap K L y) := by
    rw [Iso.inv_comp_eq]
    exact (geometricFibreIso_ground K L y).symm
  have hm (j : Fin 4) : GeneralMarkedFibre.fieldMark K L (inducedFieldMap K L y)
      (SmoothParameterChanges.labelPermutation (fieldPatch K L y) j) ≫
        (geometricFibreIso K L y).inv = fibreMark K L y j := by
    rw [← geometricFibreIso_mark, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply rationalComponentStable_transport L (geometricFibreIso K L y).symm _
    (fibreMark K L y) hm _ _ hg
  exact rationalComponentStable_reindex _
    (SmoothParameterChanges.labelPermutation (fieldPatch K L y)) _
      (field_componentStable L K (inducedFieldMap K L y) (inducedFieldMap_ne_one K L y))

variable {L y}

def globalStable : PointedRationalStableFamily (projectiveLine K) 4 where
  prestable := globalPrestable K
  componentStable := by
    intro E _ z
    exact globalField_componentStable K E z

variable {T : Scheme.{0}} (g : T ⟶ projectiveLine K)

instance changed_proper : IsProper (changedProjection K g) := by
  change IsProper (pullback.snd (projection K) g)
  infer_instance
instance changed_flat : Flat (changedProjection K g) := by
  change Flat (pullback.snd (projection K) g)
  infer_instance
instance changed_lfp : LocallyOfFinitePresentation (changedProjection K g) := by
  change LocallyOfFinitePresentation (pullback.snd (projection K) g)
  infer_instance
instance changed_connected : GeometricallyConnected (changedProjection K g) := by
  change GeometricallyConnected (pullback.snd (projection K) g)
  infer_instance
instance changed_reduced : GeometricallyReduced (changedProjection K g) := by
  change GeometricallyReduced (pullback.snd (projection K) g)
  infer_instance

theorem changedMark_disjoint (a b : Fin 4) (hab : a ≠ b) :
    Disjoint (Set.range (changedMark K g a)) (Set.range (changedMark K g b)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  apply (Set.disjoint_left.mp (sectionMap_disjoint K a b hab))
    (a := (pullback.fst (projection K) g) (changedMark K g a x))
  · exact ⟨g x, (congrArg (fun f : T ⟶ Total K => f x) (changedMark_total K g a)).symm⟩
  · exact ⟨g y, (congrArg (fun f : T ⟶ Total K => f y) (changedMark_total K g b)).symm.trans
      (congrArg (pullback.fst (projection K) g) hy)⟩

def changedSmoothSection (j : Fin 4) :
    SmoothSectionNeighbourhood (changedProjection K g) (changedMark K g j) := by
  let N := globalSmoothSection K j
  have hj : IsOpenImmersion N.j := N.open_j
  let V := pullback (pullback.fst (projection K) g) N.j
  let v : V ⟶ Changed K g := pullback.fst _ _
  have hv : IsOpenImmersion v := inferInstance
  have hp : IsPullback (pullback.snd (pullback.fst (projection K) g) N.j)
      (v ≫ changedProjection K g) (N.j ≫ projection K) g :=
    (IsPullback.of_hasPullback (pullback.fst (projection K) g) N.j).flip.paste_vert
      (IsPullback.of_hasPullback (projection K) g)
  have hs : Smooth (v ≫ changedProjection K g) :=
    MorphismProperty.of_isPullback (P := @Smooth) hp N.smooth
  let lv : T ⟶ V := pullback.lift (changedMark K g j) (g ≫ N.sectionLift) (by
    rw [changedMark_total, Category.assoc, N.factor])
  exact {
    U := V
    j := v
    open_j := hv
    sectionLift := lv
    factor := pullback.lift_fst _ _ _
    smooth := hs }

variable (L) (z : Spec (CommRingCat.of L) ⟶ T)

def changedOriginalIso : pullback (changedProjection K g) z ≅
    GeneralFieldFibre.Fibre K L (inducedFieldMap K L (z ≫ g)) :=
  changedFibreIso K L g z ≪≫ geometricFibreIso K L (z ≫ g)

@[reassoc] theorem changedOriginalIso_ground : (changedOriginalIso K L g z).hom ≫
    GeneralFieldFibre.structureMorphism K L (inducedFieldMap K L (z ≫ g)) =
      pullback.snd (changedProjection K g) z := by
  rw [changedOriginalIso, Iso.trans_hom, Category.assoc, geometricFibreIso_ground,
    changedFibreIso_ground]

@[reassoc] theorem changedOriginalIso_mark (j : Fin 4) :
    changedFibreMark K L g z j ≫ (changedOriginalIso K L g z).hom =
      GeneralMarkedFibre.fieldMark K L (inducedFieldMap K L (z ≫ g))
        (SmoothParameterChanges.labelPermutation (fieldPatch K L (z ≫ g)) j) := by
  rw [changedOriginalIso, Iso.trans_hom, ← Category.assoc, changedFibreIso_mark,
    geometricFibreIso_mark]

def changedPrestable : PointedPrestableFamily T 0 4 where
  curve := Changed K g
  projection := changedProjection K g
  proper := inferInstance
  flat := inferInstance
  lfp := inferInstance
  connected := inferInstance
  reduced := inferInstance
  geometricFibres E _ w := fieldDataOfIso K E (pullback.snd (changedProjection K g) w)
    (inducedFieldMap K E (w ≫ g)) (changedOriginalIso K E g w) (changedOriginalIso_ground K E g w)
  marks := changedMark K g
  section_eq := changedMark_ground K g
  disjoint := changedMark_disjoint K g
  smoothMarks := changedSmoothSection K g

theorem changedField_componentStable : RationalComponentStable
    (pullback.snd (changedProjection K g) z) (changedFibreMark K L g z) := by
  have hg : (changedFibreIso K L g z).inv ≫ pullback.snd (changedProjection K g) z =
      pullback.snd (projection K) (z ≫ g) := by
    rw [Iso.inv_comp_eq]
    exact (changedFibreIso_ground K L g z).symm
  have hm (j : Fin 4) : fibreMark K L (z ≫ g) j ≫ (changedFibreIso K L g z).inv =
      changedFibreMark K L g z j := by
    rw [← changedFibreIso_mark, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact rationalComponentStable_transport L (changedFibreIso K L g z).symm _ _ hm _ _ hg
    (globalField_componentStable K L (z ≫ g))

def changedStable : PointedRationalStableFamily T 4 where
  prestable := changedPrestable K g
  componentStable := by
    intro E _ w
    exact changedField_componentStable K E g w

end WP.Geometry.GlobalStability
