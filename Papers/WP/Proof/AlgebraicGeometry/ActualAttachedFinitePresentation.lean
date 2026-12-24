import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedClosedCrossing

/-! The closed union has finite presentation over the original affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

private theorem quotient_ker {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (t : A →+* B) (u : B →+* C) (ht : t.FinitePresentation)
    (he : (u.comp t).FinitePresentation) (hu : Function.Surjective u) :
    (RingHom.ker u).FG := by
  let _ := t.toAlgebra
  let _ := (u.comp t).toAlgebra
  let _ : Algebra.FinitePresentation A B := ht
  let _ : Algebra.FinitePresentation A C := he
  let v : B →ₐ[A] C := ⟨u, fun _ => rfl⟩
  exact Algebra.FinitePresentation.ker_fG_of_surjective v hu

theorem closed_fg [IsAffine S] (r : Z ⟶ S) [LocallyOfFinitePresentation r]
    (u : X ⟶ Z) [IsClosedImmersion u] [LocallyOfFinitePresentation (u ≫ r)]
    (U : Z.affineOpens) : (u.ker.ideal U).FG := by
  rw [Scheme.Hom.ker_apply]
  apply quotient_ker (r.appLE ⊤ U le_top).hom _
    (r.finitePresentation_appLE (isAffineOpen_top _) U.2 _)
    _ (u.app_surjective U U.2)
  rw [← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact (u ≫ r).finitePresentation_appLE (isAffineOpen_top _) (U.2.preimage u) _

theorem presentation [IsAffine S] (r : Z ⟶ S) [LocallyOfFinitePresentation r]
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    [LocallyOfFinitePresentation (i ≫ r)] [LocallyOfFinitePresentation (j ≫ r)]
    (w : W ⟶ Z) [IsClosedImmersion w] (hw : w.ker = i.ker * j.ker) :
    LocallyOfFinitePresentation (w ≫ r) := by
  let V (U : Z.affineOpens) : W.affineOpens := ⟨_, U.2.preimage w⟩
  apply HasRingHomProperty.of_iSup_eq_top (P := @LocallyOfFinitePresentation) V
    (w.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z))
  intro U
  have hfg : (RingHom.ker (w.app U).hom).FG := by
    rw [← Scheme.Hom.ker_apply w U, hw, ideal_mul, Pi.mul_apply]
    exact (closed_fg r i U).mul (closed_fg r j U)
  have h := (RingHom.FinitePresentation.of_surjective _ (w.app_surjective U U.2) hfg).comp
    (r.finitePresentation_appLE (isAffineOpen_top _) U.2 le_top)
  rw [← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
