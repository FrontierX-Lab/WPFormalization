import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteOrderedCechComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Degree-zero ordered Čech homology identifies with the original global sections. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

variable {R : Type} [CommRing R] {X : TopCat.{0}} {m : ℕ}
  (F : TopCat.Sheaf (ModuleCat R) X) (U : Fin m → Opens X)

private abbrev C := actualFiniteOrderedCechComplex F U

/-- Genuine sections of the original sheaf are precisely ordered degree-zero cycles. -/
def actualFiniteOrderedCechTopEquivDegreeZeroCycles (hCover : iSup U = ⊤) :
    F.obj.obj (op ⊤) ≃ₗ[R] LinearMap.ker ((C F U).d 0 1).hom :=
  LinearEquiv.ofBijective ((actualFiniteOrderedCech_topCochain F U).codRestrict _ fun a =>
      actualFiniteOrderedCech_topCochain_cycle F U a)
    ⟨fun a b h => actualFiniteOrderedCech_topCochain_injective F U hCover (congrArg Subtype.val h),
      fun z => by
        obtain ⟨a, ha⟩ := exists_topSection_of_actualOrderedCechCycle F U hCover z.val z.property
        exact ⟨a, Subtype.ext (funext ha)⟩⟩

private def originalOrderedZeroCyclesIso :
    (C F U).cycles 0 ≅ ModuleCat.of R (LinearMap.ker ((C F U).d 0 1).hom) :=
  (C F U).cyclesIsoSc' 0 0 1 (by simp)
    (ComplexShape.next_eq' _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl)) ≪≫
      ((C F U).sc' 0 0 1).moduleCatCyclesIso

private theorem originalOrderedZeroCyclesIso_iCycles :
    (originalOrderedZeroCyclesIso F U).inv ≫ (C F U).iCycles 0 =
      ModuleCat.ofHom (LinearMap.ker ((C F U).d 0 1).hom).subtype := by
  unfold originalOrderedZeroCyclesIso
  rw [Iso.trans_inv, Category.assoc, HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  exact ((C F U).sc' 0 0 1).moduleCatCyclesIso_inv_iCycles

/-- The canonical map from original global sections to the homology of their
ordered degree-zero restrictions is a linear equivalence. -/
def actualFiniteOrderedCechTopEquivHomologyZero (hCover : iSup U = ⊤) :
    F.obj.obj (op ⊤) ≃ₗ[R] (C F U).homology 0 :=
  actualFiniteOrderedCechTopEquivDegreeZeroCycles F U hCover ≪≫ₗ
    (originalOrderedZeroCyclesIso F U).symm.toLinearEquiv ≪≫ₗ
    ((C F U).isoHomologyπ₀).toLinearEquiv

/-- Recover the actual degree-zero restricted cochain from its homology class. -/
theorem actualFiniteOrderedCechTopEquivHomologyZero_restrict
    (hCover : iSup U = ⊤) (a : F.obj.obj (op ⊤)) :
    (C F U).iCycles 0 (((C F U).isoHomologyπ₀).inv
      (actualFiniteOrderedCechTopEquivHomologyZero F U hCover a)) =
        actualFiniteOrderedCech_topCochain F U a := by
  let e := (C F U).isoHomologyπ₀
  let z := actualFiniteOrderedCechTopEquivDegreeZeroCycles F U hCover a
  change (C F U).iCycles 0 (e.inv (e.hom ((originalOrderedZeroCyclesIso F U).inv z))) = _
  rw [Iso.hom_inv_id_apply]
  exact ConcreteCategory.congr_hom (originalOrderedZeroCyclesIso_iCycles F U) z

/-- An actual chain map that commutes with restricting a particular original
global section also commutes with its corresponding zero homology class. -/
theorem actualFiniteOrderedCechTopEquivHomologyZero_map
    {G : TopCat.Sheaf (ModuleCat R) X} (f : C F U ⟶ C G U)
    (hCover : iSup U = ⊤) (a : F.obj.obj (op ⊤)) (b : G.obj.obj (op ⊤))
    (h : f.f 0 (actualFiniteOrderedCech_topCochain F U a) =
      actualFiniteOrderedCech_topCochain G U b) :
    HomologicalComplex.homologyMap f 0 (actualFiniteOrderedCechTopEquivHomologyZero F U hCover a) =
      actualFiniteOrderedCechTopEquivHomologyZero G U hCover b := by
  apply ((C G U).isoHomologyπ₀.symm.toLinearEquiv).injective
  apply (ModuleCat.mono_iff_injective ((C G U).iCycles 0)).mp inferInstance
  let z := actualFiniteOrderedCechTopEquivHomologyZero F U hCover a
  change (C G U).iCycles 0 ((C G U).isoHomologyπ₀.inv (HomologicalComplex.homologyMap f 0 z)) =
    (C G U).iCycles 0 ((C G U).isoHomologyπ₀.inv
      (actualFiniteOrderedCechTopEquivHomologyZero G U hCover b))
  rw [show (C G U).isoHomologyπ₀.inv (HomologicalComplex.homologyMap f 0 z) =
      HomologicalComplex.cyclesMap f 0 ((C F U).isoHomologyπ₀.inv z) from
        ConcreteCategory.congr_hom (CochainComplex.isoHomologyπ₀_inv_naturality f) z]
  rw [show (C G U).iCycles 0
      (HomologicalComplex.cyclesMap f 0 ((C F U).isoHomologyπ₀.inv z)) =
        f.f 0 ((C F U).iCycles 0 ((C F U).isoHomologyπ₀.inv z)) from
          ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f 0) _]
  rw [actualFiniteOrderedCechTopEquivHomologyZero_restrict,
    actualFiniteOrderedCechTopEquivHomologyZero_restrict]
  exact h

end WP.AlgebraicGeometry.AffineH1
