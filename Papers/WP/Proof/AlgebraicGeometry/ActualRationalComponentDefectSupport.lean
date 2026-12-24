import Papers.WP.Proof.AlgebraicGeometry.ActualRationalComponentSingleLocus
import Mathlib.Topology.Sheaves.Abelian

/-! Away from the actual component intersections, the structure-module
defect of the disjoint component comparison has zero stalks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem unitComparison_openRestriction_isIso {X Y : Scheme.{0}}
    (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)] :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h : IsIso ((f ∣_ U).app V) :=
    (f ∣_ U).isIso_app V (by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top)
  rw [morphismRestrict_app] at h
  have hF : IsIso (f.app (U.ι ''ᵁ V)) :=
    IsIso.of_isIso_comp_right _
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U V)).op)
  exact (ConcreteCategory.isIso_iff_bijective (f.app (U.ι ''ᵁ V))).mp hF

variable {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}
  [IsReduced X] [Finite (IrreducibleComponent X)]
  {q : X ⟶ Spec (CommRingCat.of K)}
  {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}
  (hStable : RationalComponentStable q s)

theorem actualRationalComponentDefect_single_restrict_zero (Z : IrreducibleComponent X) :
    IsZero ((Scheme.Modules.restrictFunctor (actualSingleComponentOpen Z).ι).obj
      (actualRationalComponentDefect hStable)) := by
  let f := actualRationalComponentCoproductMap hStable
  let U := actualSingleComponentOpen Z
  let : IsIso (f ∣_ U) := actualRationalComponentCoproduct_single_isIso hStable Z
  let a := actualRationalComponentUnit hStable
  let : IsIso ((Scheme.Modules.restrictFunctor U.ι).map a) :=
    unitComparison_openRestriction_isIso f U
  exact IsZero.of_iso (isZero_cokernel_of_epi ((Scheme.Modules.restrictFunctor U.ι).map a))
    (PreservesCokernel.iso (Scheme.Modules.restrictFunctor U.ι) a)

theorem actualRationalComponentDefect_stalk_zero_of_not_overlap {x : ↥X}
    (hx : x ∉ irreducibleComponentOverlap X) :
    IsZero ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj
      (actualRationalComponentDefect hStable)) := by
  obtain ⟨Z,hZ⟩ := exists_actualSingleComponentOpen_of_not_mem_overlap hx
  let U := actualSingleComponentOpen Z
  let D := actualRationalComponentDefect hStable
  let y : U := ⟨x,hZ⟩
  have hZero : IsZero ((Scheme.Modules.restrictFunctor U.ι).obj D) :=
    actualRationalComponentDefect_single_restrict_zero hStable Z
  have hLocal := Functor.map_isZero (Scheme.Modules.toPresheaf U.toScheme ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y) hZero
  exact hLocal.of_iso ((Scheme.Modules.restrictStalkNatIso U.ι y).app D).symm

end WP.AlgebraicGeometry.MarkedCurves
