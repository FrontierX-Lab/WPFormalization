import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedIsoScalar
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian

/-! The original marked arrow scalar map is the marked Cartesian pullback on the actual curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (A B A' B' : R)

private abbrev j := Spec.algebraMap R S
private abbrev q := toBase R A B
private abbrev s : Fin 1 → (Spec (CommRingCat.of R) ⟶ projectiveCurve R A B) :=
  fun _ => mark R A B
private abbrev hs (i : Fin 1) : s R A B i ≫ q R A B = 𝟙 _ := mark_section R A B

/-- The marked scalar model compares with the actual Cartesian universal family. -/
def actualMarkedCubicCartesianScalarModel :
    MarkedFamilyIso (toBase S (algebraMap R S A) (algebraMap R S B))
      (pullback.snd (q R A B) (j R S))
      (fun _ => mark S (algebraMap R S A) (algebraMap R S B))
      (cartesianMarks (q R A B) (j R S) (s R A B) (hs R A B)) :=
  ⟨projectiveCurveBaseChange R S A B, projectiveCurveBaseChange_toBase R S A B,
    fun _ => projectiveCurveBaseChange_mark R S A B⟩

/-- The exact scalar change of a marked projective arrow induces the same arrow as the original
Cartesian pullback, after identifying the two original projective models. -/
theorem markedCubicIsoScalarChange_trans_cartesianScalarModel
    (e : MarkedCubicIso R A B A' B') :
    (markedCubicIsoScalarChange (S := S) e).trans
        (actualMarkedCubicCartesianScalarModel R S A' B') =
      (actualMarkedCubicCartesianScalarModel R S A B).trans
        (e.cartesian (j R S) (hs R A B) (hs R A' B')) := by
  let m := markedCubicIsoScalarChange (S := S) e
  let C := actualMarkedCubicCartesianScalarModel R S A B
  let C' := actualMarkedCubicCartesianScalarModel R S A' B'
  let e₀ := e.cartesian (j R S) (hs R A B) (hs R A' B')
  change m.trans C' = C.trans e₀
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply pullback.hom_ext
  · change (m.iso.hom ≫ C'.iso.hom) ≫ pullback.fst (q R A' B') (j R S) =
      (C.iso.hom ≫ e₀.iso.hom) ≫ pullback.fst (q R A' B') (j R S)
    rw [Category.assoc, Category.assoc]
    have he := e.cartesian_hom_fst (j R S) (hs R A B) (hs R A' B')
    change e₀.iso.hom ≫ pullback.fst (q R A' B') (j R S) =
      pullback.fst (q R A B) (j R S) ≫ e.iso.hom at he
    rw [he, ← Category.assoc C.iso.hom]
    exact markedCubicIsoScalarChange_comp (S := S) e
  · exact (m.trans C').hom_over.trans (C.trans e₀).hom_over.symm

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
