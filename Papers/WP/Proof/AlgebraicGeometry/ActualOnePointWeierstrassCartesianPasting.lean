import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassScalarComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedCartScalarComparison
import Papers.WP.Proof.Geometry.ActualPointedPrestableConicBaseChange

/-! The original short cubic comparison commutes with pasting the actual Cartesian squares. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  (A B : R)

private abbrev a := algebraMap R S A
private abbrev b := algebraMap R S B
private abbrev q := toBase R A B
private abbrev q₂ := toBase T (algebraMap S T (a R S A)) (algebraMap S T (b R S B))
private abbrev j := Spec.algebraMap R S
private abbrev k := Spec.algebraMap S T

/-- The first projection of the genuine Cartesian cubic is over the original scalar morphism. -/
theorem projectiveCurveScalarMorphism_over_actual :
    projectiveCurveScalarMorphism R S A B ≫ q R A B =
      toBase S (a R S A) (b R S B) ≫ j R S := by
  unfold projectiveCurveScalarMorphism
  rw [Category.assoc, pullback.condition, ← Category.assoc, projectiveCurveBaseChange_toBase]

/-- The second scalar-changed cubic maps into the iterated actual pullback. -/
def actualMarkedCubicIntoIteratedCartesian :
    projectiveCurve T (algebraMap S T (a R S A)) (algebraMap S T (b R S B)) ⟶
      pullback (pullback.snd (q R A B) (j R S)) (k S T) :=
  pullback.lift (projectiveCurveScalarMorphism S T (a R S A) (b R S B) ≫
      (projectiveCurveBaseChange R S A B).hom) (q₂ R S T A B) (by
    rw [Category.assoc, projectiveCurveBaseChange_toBase,
      projectiveCurveScalarMorphism_over_actual])

private abbrev m : Fin 1 → (Spec (CommRingCat.of R) ⟶ projectiveCurve R A B) :=
  fun _ => mark R A B

private abbrev hm (i : Fin 1) : m R A B i ≫ q R A B = 𝟙 _ := mark_section R A B

/-- The iterated geometric lift is the actual pullback of the first marked model, composed with
its second short cubic chart. -/
theorem actualMarkedCubicIntoIteratedCartesian_eq_cartesian :
    let C := actualMarkedCubicCartesianScalarModel R S A B
    let D := C.cartesian (k S T) (fun _ => mark_section S (a R S A) (b R S B))
      (cartesianMarks_snd (q R A B) (j R S) (m R A B) (hm R A B))
    actualMarkedCubicIntoIteratedCartesian R S T A B =
      (projectiveCurveBaseChange S T (a R S A) (b R S B)).hom ≫ D.iso.hom := by
  let C := actualMarkedCubicCartesianScalarModel R S A B
  let D := C.cartesian (k S T) (fun _ => mark_section S (a R S A) (b R S B))
    (cartesianMarks_snd (q R A B) (j R S) (m R A B) (hm R A B))
  let M := projectiveCurveBaseChange S T (a R S A) (b R S B)
  change actualMarkedCubicIntoIteratedCartesian R S T A B = M.hom ≫ D.iso.hom
  apply pullback.hom_ext
  · rw [actualMarkedCubicIntoIteratedCartesian, pullback.lift_fst, Category.assoc]
    have h := C.cartesian_hom_fst (k S T) (fun _ => mark_section S (a R S A) (b R S B))
      (cartesianMarks_snd (q R A B) (j R S) (m R A B) (hm R A B))
    change D.iso.hom ≫ pullback.fst (pullback.snd (q R A B) (j R S)) (k S T) =
      pullback.fst (toBase S (a R S A) (b R S B)) (k S T) ≫ C.iso.hom at h
    change M.hom ≫ pullback.fst (toBase S (a R S A) (b R S B)) (k S T) ≫ C.iso.hom =
      (M.hom ≫ D.iso.hom) ≫ pullback.fst (pullback.snd (q R A B) (j R S)) (k S T)
    rw [Category.assoc M.hom D.iso.hom, h]
  · rw [actualMarkedCubicIntoIteratedCartesian, pullback.lift_snd, Category.assoc]
    exact (projectiveCurveBaseChange_toBase S T (a R S A) (b R S B)).symm.trans
      (congrArg (fun f => M.hom ≫ f) D.hom_over).symm

/-- The original affine ground morphisms compose in the same order as the original coefficients. -/
theorem actualWeierstrassScalarStructure_comp :
    let _ : Algebra R T := actualWeierstrassCompositeAlgebra R S T
    k S T ≫ j R S = Spec.algebraMap R T := by
  let : Algebra R T := actualWeierstrassCompositeAlgebra R S T
  change Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S)) =
    Spec.map (CommRingCat.ofHom ((algebraMap S T).comp (algebraMap R S)))
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

/-- Pasting the original two scalar squares induces exactly the original direct base-change
morphism, on the entire projective short cubic, over the original coefficient base. -/
theorem projectiveCurveBaseChange_paste_actual :
    let _ : Algebra R T := actualWeierstrassCompositeAlgebra R S T
    actualMarkedCubicIntoIteratedCartesian R S T A B ≫
      (iteratedPullbackIso (q R A B) (j R S) (k S T)).hom ≫
        (pullback.congrHom rfl (actualWeierstrassScalarStructure_comp R S T)).hom =
      (projectiveCurveBaseChange R T A B).hom := by
  let : Algebra R T := actualWeierstrassCompositeAlgebra R S T
  let l := actualMarkedCubicIntoIteratedCartesian R S T A B
  let e := iteratedPullbackIso (q R A B) (j R S) (k S T)
  let c := pullback.congrHom (f₁ := q R A B) rfl (actualWeierstrassScalarStructure_comp R S T)
  change l ≫ e.hom ≫ c.hom = (projectiveCurveBaseChange R T A B).hom
  have hc₁ : c.hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
    simp [c, pullback.congrHom]
  have hc₂ : c.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
    simp [c, pullback.congrHom]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hc₁]
    change l ≫ e.hom ≫ pullback.fst _ _ = projectiveCurveScalarMorphism R T A B
    rw [show e.hom ≫ pullback.fst _ _ =
        pullback.fst (pullback.snd (q R A B) (j R S)) (k S T) ≫
          pullback.fst (q R A B) (j R S) from iteratedPullbackIso_fst _ _ _,
      ← Category.assoc]
    rw [show l ≫ pullback.fst _ _ =
        projectiveCurveScalarMorphism S T (a R S A) (b R S B) ≫
          (projectiveCurveBaseChange R S A B).hom from pullback.lift_fst _ _ _, Category.assoc]
    exact projectiveCurveScalarMorphism_comp_actual R S T A B
  · rw [Category.assoc, Category.assoc, hc₂, projectiveCurveBaseChange_toBase]
    rw [show e.hom ≫ pullback.snd _ _ = pullback.snd _ _ from iteratedPullbackIso_snd _ _ _]
    exact pullback.lift_snd _ _ _

section PrescribedScalarAlgebra

variable [direct : Algebra R T]

omit [Algebra S T] in
/-- A prescribed final coefficient algebra is the actual composed scalar algebra when the two
original ring maps agree. Using a plain ring map keeps this comparison independent of the
prescribed algebra data. -/
theorem actualWeierstrassCompositeAlgebra_eq_of_ringHom
    (φ : S →+* T) (h : φ.comp (algebraMap R S) = algebraMap R T) :
    let _ : Algebra S T := φ.toAlgebra
    actualWeierstrassCompositeAlgebra R S T = direct := by
  let : Algebra S T := φ.toAlgebra
  exact Algebra.algebra_ext (actualWeierstrassCompositeAlgebra R S T) direct
    (fun r => RingHom.congr_fun h r)

end PrescribedScalarAlgebra

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
