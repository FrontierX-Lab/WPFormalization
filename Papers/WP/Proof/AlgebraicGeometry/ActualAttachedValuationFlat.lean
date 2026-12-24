import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedJointRestriction

/-! Flatness of a schematic union over a valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

private theorem flat_pair {R A B C : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing A] [CommRing B] [CommRing C] (t : R →+* A) (u : A →+* B) (v : A →+* C)
    (hu : (u.comp t).Flat) (hv : (v.comp t).Flat)
    (h : ∀ x, u x = 0 → v x = 0 → x = 0) : t.Flat := by
  let _ := t.toAlgebra
  let _ := (u.comp t).toAlgebra
  let _ := (v.comp t).toAlgebra
  let _ : Module.Flat R B := hu
  let _ : Module.Flat R C := hv
  change Module.Flat R A
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
  apply bot_unique
  intro x hx
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  change t a.val * x = 0 at ha
  apply h
  · have hb : u x ∈ Submodule.torsion R B := by
      apply (Submodule.mem_torsion_iff _).mpr
      exact ⟨a, (map_mul u _ _).symm.trans ((congrArg u ha).trans (map_zero _))⟩
    rwa [Module.Flat.torsion_eq_bot, Submodule.mem_bot] at hb
  · have hc : v x ∈ Submodule.torsion R C := by
      apply (Submodule.mem_torsion_iff _).mpr
      exact ⟨a, (map_mul v _ _).symm.trans ((congrArg v ha).trans (map_zero _))⟩
    rwa [Module.Flat.torsion_eq_bot, Submodule.mem_bot] at hc

variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]

theorem flat (r : Z ⟶ Spec (CommRingCat.of R))
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    [Flat (i ≫ r)] [Flat (j ≫ r)] (e : i.ker ⊓ j.ker = ⊥) : Flat r := by
  apply HasRingHomProperty.of_iSup_eq_top (P := @Flat) (fun U => U)
    (iSup_affineOpens_eq_top Z)
  intro U
  let z := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  rw [← RingHom.Flat.respectsIso.cancel_left_isIso z]
  apply flat_pair _ (i.app U).hom (j.app U).hom _ _ (joint_zero e U)
  · rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, RingHom.Flat.respectsIso.cancel_left_isIso z,
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact (i ≫ r).flat_appLE (isAffineOpen_top _) (U.2.preimage i) _
  · rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, RingHom.Flat.respectsIso.cancel_left_isIso z,
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact (j ≫ r).flat_appLE (isAffineOpen_top _) (U.2.preimage j) _

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
