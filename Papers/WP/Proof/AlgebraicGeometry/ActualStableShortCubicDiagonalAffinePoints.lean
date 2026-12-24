import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassIsomorphismScheme
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedProjectiveBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassStableInvariants
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! The diagonal scheme's affine points give the original Cartesian stable family arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S X X' Y Y' : Scheme.{0}} {n : ℕ}
  {p : X ⟶ S} {p' : X' ⟶ S} {q : Y ⟶ S} {q' : Y' ⟶ S}
  {s : Fin n → (S ⟶ X)} {s' : Fin n → (S ⟶ X')}
  {t : Fin n → (S ⟶ Y)} {t' : Fin n → (S ⟶ Y')}

/-- Comparing actual original schemes and marks induces the original arrow equivalence. -/
def actualMarkedFamilyIsoCongr (E : MarkedFamilyIso p p' s s') (E' : MarkedFamilyIso q q' t t') :
    MarkedFamilyIso p q s t ≃ MarkedFamilyIso p' q' s' t' where
  toFun a := E.symm.trans (a.trans E')
  invFun a := E.trans (a.trans E'.symm)
  left_inv a := by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    simp [MarkedFamilyIso.trans, MarkedFamilyIso.symm]
  right_inv a := by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    simp [MarkedFamilyIso.trans, MarkedFamilyIso.symm]

namespace WeierstrassProjective

variable {R U : Type} [CommRing R] [CommRing U] [Algebra ℚ R] [Algebra R U]
  (A B A' B' : R)
  (h : ∀ I : Ideal R, I.IsPrime → ¬ (A ∈ I ∧ B ∈ I))
  (h' : ∀ I : Ideal R, I.IsPrime → ¬ (A' ∈ I ∧ B' ∈ I))

private abbrev scalar := Spec.algebraMap R U
private abbrev a := algebraMap R U A
private abbrev b := algebraMap R U B
private abbrev a' := algebraMap R U A'
private abbrev b' := algebraMap R U B'

private abbrev StableCubicBaseChange :=
  cartesianStableFamily (cubicStableMarkedCurveFamily R A B h) (scalar (R := R) (U := U))

/-- The same genuine Cartesian stable family is identified with the short projective model. -/
def actualStableShortCubicCartesianIso :
    MarkedFamilyIso (toBase U (a (U := U) A) (b B))
      (StableCubicBaseChange (U := U) A B h).prestable.projection
      (fun _ => mark U (a A) (b B)) (StableCubicBaseChange (U := U) A B h).prestable.marks :=
  ⟨projectiveCurveBaseChange R U A B, projectiveCurveBaseChange_toBase R U A B,
    fun _ => projectiveCurveBaseChange_mark R U A B⟩

/-- The representing affine scheme gives the actual stable Cartesian arrows over the same base. -/
def actualStableShortCubicIsomorphismScheme_affinePoints
    (h₂ : IsUnit (2 : U)) (h₃ : IsUnit (3 : U)) :
    {f : Spec (CommRingCat.of U) ⟶
      Spec (CommRingCat.of (actualWeierstrassRescaleCoordinateRing A B A' B')) //
      f ≫ actualMarkedCubicIsomorphismStructure A B A' B' = scalar (R := R) (U := U)} ≃
      (StableCubicBaseChange (U := U) A B h ⟶ StableCubicBaseChange (U := U) A' B' h') :=
  (actualMarkedCubicIsomorphismScheme_points A B A' B' h₂ h₃).trans
    (actualMarkedFamilyIsoCongr (actualStableShortCubicCartesianIso A B h)
      (actualStableShortCubicCartesianIso A' B' h'))

end WeierstrassProjective

end WP.AlgebraicGeometry.MarkedCurves
