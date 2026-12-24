import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCartesianPasting
import Papers.WP.Proof.AlgebraicGeometry.ActualStableShortCubicDiagonalAffinePoints
import Papers.WP.Proof.AlgebraicGeometry.StableFamilyBaseChangeCoherence

/-! The original stable family charts and their two true Cartesian scalar maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Equality of actual base maps transports the stable Cartesian family through the canonical
pullback scheme, without changing its original relative projection. -/
theorem actualStableCartesianBaseEquality_hom {S T : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) {f₀ f₁ : T ⟶ S} (h : f₀ = f₁) :
    (eqToIso (congrArg (cartesianStableFamily F) h)).hom.iso.hom =
      (pullback.congrHom rfl h).hom := by
  subst f₁
  change 𝟙 _ = (pullback.congrHom rfl rfl).hom
  simp [pullback.congrHom]

/-- The inverse original marked arrow pulls back to the inverse of the same original arrow. -/
theorem actualMarkedFamilyIso_cartesian_symm
    {X Y S T : Scheme.{0}} {n : ℕ} {p : X ⟶ S} {q : Y ⟶ S}
    {s : Fin n → (S ⟶ X)} {t : Fin n → (S ⟶ Y)} (a : MarkedFamilyIso p q s t)
    (f : T ⟶ S) (hs : ∀ i, s i ≫ p = 𝟙 S) (ht : ∀ i, t i ≫ q = 𝟙 S) :
    a.symm.cartesian f ht hs = (a.cartesian f hs ht).symm := by
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  rfl

namespace WeierstrassProjective

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra ℚ R]
  [Algebra R S] [Algebra S T] (A B : R)
  (h : ∀ I : Ideal R, I.IsPrime → ¬ (A ∈ I ∧ B ∈ I))

private abbrev F := cubicStableMarkedCurveFamily R A B h
private abbrev j := Spec.algebraMap R S
private abbrev k := Spec.algebraMap S T
private abbrev a := algebraMap R S A
private abbrev b := algebraMap R S B

/-- The comparison used for the direct marked cubic arrow is exactly the one obtained by
pasting its original two Cartesian comparisons in the stable family groupoid. -/
theorem actualStableShortCubicCartesianIso_paste :
    let _ : Algebra R T := actualWeierstrassCompositeAlgebra R S T
    let E := actualStableShortCubicCartesianIso (U := S) A B h
    let E' := E.cartesian (k (S := S) (T := T)) (fun _ => mark_section S (a (S := S) A) (b B))
      (cartesianStableFamily (F A B h) (j (R := R) (S := S))).prestable.section_eq
    let δ := (cartesianStableFamilyComposition (j (R := R) (S := S))
      (k (S := S) (T := T))).app (F A B h)
    let ε := eqToIso (congrArg (cartesianStableFamily (F A B h))
      (actualWeierstrassScalarStructure_comp R S T))
    actualStableShortCubicCartesianIso (U := T) A B h =
      (actualMarkedCubicCartesianScalarModel S T (a (S := S) A) (b B)).trans
        (E'.trans (δ.hom.trans ε.hom)) := by
  let : Algebra R T := actualWeierstrassCompositeAlgebra R S T
  let j₀ := j (R := R) (S := S)
  let k₀ := k (S := S) (T := T)
  let E := actualStableShortCubicCartesianIso (U := S) A B h
  let E' := E.cartesian k₀ (fun _ => mark_section S (a (S := S) A) (b B))
    (cartesianStableFamily (F A B h) j₀).prestable.section_eq
  let δ := (cartesianStableFamilyComposition j₀ k₀).app (F A B h)
  let ε := eqToIso (congrArg (cartesianStableFamily (F A B h))
    (actualWeierstrassScalarStructure_comp R S T))
  let C := actualMarkedCubicCartesianScalarModel S T (a (S := S) A) (b B)
  change actualStableShortCubicCartesianIso (U := T) A B h =
    C.trans (E'.trans (δ.hom.trans ε.hom))
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  change (projectiveCurveBaseChange R T A B).hom =
    C.iso.hom ≫ E'.iso.hom ≫
      (iteratedPullbackIso (toBase R A B) j₀ k₀).hom ≫ ε.hom.iso.hom
  have hε : ε.hom.iso.hom =
      (pullback.congrHom (f₁ := toBase R A B) rfl
        (actualWeierstrassScalarStructure_comp R S T)).hom :=
    actualStableCartesianBaseEquality_hom (F A B h) (actualWeierstrassScalarStructure_comp R S T)
  have hC : actualMarkedCubicIntoIteratedCartesian R S T A B = C.iso.hom ≫ E'.iso.hom :=
    actualMarkedCubicIntoIteratedCartesian_eq_cartesian R S T A B
  rw [hε, ← Category.assoc C.iso.hom, ← hC]
  exact (projectiveCurveBaseChange_paste_actual R S T A B).symm

end WeierstrassProjective

end WP.AlgebraicGeometry.MarkedCurves
