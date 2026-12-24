import Papers.WP.Proof.AlgebraicGeometry.ActualStableShortCubicCartesianPasting
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassIsomorphismNaturality

/-! The short cubic isomorphism comparison intertwines the original stable Cartesian arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra ℚ R]
  [Algebra R S] [Algebra S T] (A B A' B' : R)
  (h : ∀ I : Ideal R, I.IsPrime → ¬ (A ∈ I ∧ B ∈ I))
  (h' : ∀ I : Ideal R, I.IsPrime → ¬ (A' ∈ I ∧ B' ∈ I))

private abbrev F := cubicStableMarkedCurveFamily R A B h
private abbrev G := cubicStableMarkedCurveFamily R A' B' h'
private abbrev j := Spec.algebraMap R S
private abbrev k := Spec.algebraMap S T
private abbrev a := algebraMap R S A
private abbrev b := algebraMap R S B
private abbrev a' := algebraMap R S A'
private abbrev b' := algebraMap R S B'

/-- Conjugating an actual short cubic arrow into the original stable families is compatible with
actual base change and its genuine direct-to-iterated comparisons. -/
theorem actualStableShortCubicCartesianArrow_naturality
    (u : MarkedCubicIso S (a (S := S) A) (b B) (a' A') (b' B')) :
    let _ : Algebra R T := actualWeierstrassCompositeAlgebra R S T
    let j₀ := j (R := R) (S := S)
    let k₀ := k (S := S) (T := T)
    let p := actualWeierstrassScalarStructure_comp R S T
    let C_F := actualStableShortCubicCartesianIso (U := S) A B h
    let C_G := actualStableShortCubicCartesianIso (U := S) A' B' h'
    let D_F := (cartesianStableFamilyComposition j₀ k₀).app (F A B h) ≪≫
      eqToIso (congrArg (cartesianStableFamily (F A B h)) p)
    let D_G := (cartesianStableFamilyComposition j₀ k₀).app (G A' B' h') ≪≫
      eqToIso (congrArg (cartesianStableFamily (G A' B' h')) p)
    let v := C_F.symm.trans (u.trans C_G)
    (actualStableShortCubicCartesianIso (U := T) A B h).symm.trans
      ((markedCubicIsoScalarChange (S := T) u).trans
        (actualStableShortCubicCartesianIso (U := T) A' B' h')) =
      D_F.inv.trans ((v.cartesian k₀ (cartesianStableFamily (F A B h) j₀).prestable.section_eq
        (cartesianStableFamily (G A' B' h') j₀).prestable.section_eq).trans D_G.hom) := by
  let : Algebra R T := actualWeierstrassCompositeAlgebra R S T
  let j₀ := j (R := R) (S := S)
  let k₀ := k (S := S) (T := T)
  let p := actualWeierstrassScalarStructure_comp R S T
  let F₀ := F A B h
  let G₀ := G A' B' h'
  let hF := (cartesianStableFamily F₀ j₀).prestable.section_eq
  let hG := (cartesianStableFamily G₀ j₀).prestable.section_eq
  let hA := fun _ : Fin 1 => mark_section S (a (S := S) A) (b B)
  let hB := fun _ : Fin 1 => mark_section S (a' (S := S) A') (b' B')
  let C_F := actualStableShortCubicCartesianIso (U := S) A B h
  let C_G := actualStableShortCubicCartesianIso (U := S) A' B' h'
  let E_F := actualStableShortCubicCartesianIso (U := T) A B h
  let E_G := actualStableShortCubicCartesianIso (U := T) A' B' h'
  let B_F := actualMarkedCubicCartesianScalarModel S T (a (S := S) A) (b B)
  let B_G := actualMarkedCubicCartesianScalarModel S T (a' (S := S) A') (b' B')
  let D_F := (cartesianStableFamilyComposition j₀ k₀).app F₀ ≪≫
    eqToIso (congrArg (cartesianStableFamily F₀) p)
  let D_G := (cartesianStableFamilyComposition j₀ k₀).app G₀ ≪≫
    eqToIso (congrArg (cartesianStableFamily G₀) p)
  let C_F' := C_F.cartesian k₀ hA hF
  let C_G' := C_G.cartesian k₀ hB hG
  let u' := u.cartesian k₀ hA hB
  let w := markedCubicIsoScalarChange (S := T) u
  let v := C_F.symm.trans (u.trans C_G)
  have hEF : E_F = B_F.trans (C_F'.trans D_F.hom) :=
    actualStableShortCubicCartesianIso_paste A B h
  have hEG : E_G = B_G.trans (C_G'.trans D_G.hom) :=
    actualStableShortCubicCartesianIso_paste A' B' h'
  have hv : v.cartesian k₀ hF hG = C_F'.symm.trans (u'.trans C_G') := by
    change (C_F.symm.trans (u.trans C_G)).cartesian k₀ hF hG = _
    rw [MarkedFamilyIso.cartesian_trans C_F.symm (u.trans C_G) k₀ hF hA hG,
      MarkedFamilyIso.cartesian_trans u C_G k₀ hA hB hG,
      actualMarkedFamilyIso_cartesian_symm C_F k₀ hA hF]
  have hw : w.trans B_G = B_F.trans u' :=
    markedCubicIsoScalarChange_trans_cartesianScalarModel S T _ _ _ _ u
  change E_F.symm.trans (w.trans E_G) =
    D_F.inv.trans ((v.cartesian k₀ hF hG).trans D_G.hom)
  rw [hEF, hEG, hv]
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  have hw' := congrArg (fun e => e.iso.hom) hw
  change w.iso.hom ≫ B_G.iso.hom = B_F.iso.hom ≫ u'.iso.hom at hw'
  have hD : D_F.inv.iso.hom = D_F.hom.iso.inv := by
    apply (cancel_mono D_F.hom.iso.hom).mp
    have h := congrArg (fun f => f.iso.hom) D_F.inv_hom_id
    change D_F.inv.iso.hom ≫ D_F.hom.iso.hom = 𝟙 _ at h
    exact h.trans D_F.hom.iso.inv_hom_id.symm
  simp only [MarkedFamilyIso.trans, MarkedFamilyIso.symm, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Category.assoc, hD]
  rw [← Category.assoc w.iso.hom, hw', Category.assoc]
  simp

section ExplicitScalar

variable [direct : Algebra R T]

omit [Algebra ℚ R] [Algebra S T] in
private theorem actualShortScalarSchemeTriangle (φ : S →+* T)
    (hφ : φ.comp (algebraMap R S) = algebraMap R T) :
    Spec.map (CommRingCat.ofHom φ) ≫ Spec.algebraMap R S = Spec.algebraMap R T := by
  change Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
    Spec.map (CommRingCat.ofHom (algebraMap R T))
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext hφ)

omit [Algebra S T] in
/-- Actual base-change naturality of the original stable arrows along a prescribed scalar map.
The coefficient transports are the four original scalar-compatibility equalities. -/
theorem actualStableShortCubicCartesianArrow_naturality_of_ringHom
    (φ : S →+* T) (hφ : φ.comp (algebraMap R S) = algebraMap R T)
    (u : MarkedCubicIso S (a (S := S) A) (b B) (a' A') (b' B')) :
    let j₀ := j (R := R) (S := S)
    let k₀ := Spec.map (CommRingCat.ofHom φ)
    let p := actualShortScalarSchemeTriangle φ hφ
    let C_F := actualStableShortCubicCartesianIso (U := S) A B h
    let C_G := actualStableShortCubicCartesianIso (U := S) A' B' h'
    let D_F := (cartesianStableFamilyComposition j₀ k₀).app (F A B h) ≪≫
      eqToIso (congrArg (cartesianStableFamily (F A B h)) p)
    let D_G := (cartesianStableFamilyComposition j₀ k₀).app (G A' B' h') ≪≫
      eqToIso (congrArg (cartesianStableFamily (G A' B' h')) p)
    let v := C_F.symm.trans (u.trans C_G)
    let w := originalMarkedCubicIsoCongr (RingHom.congr_fun hφ A) (RingHom.congr_fun hφ B)
      (RingHom.congr_fun hφ A') (RingHom.congr_fun hφ B') (markedCubicIsoScalarChangeOfHom φ u)
    (actualStableShortCubicCartesianIso (U := T) A B h).symm.trans
      (w.trans (actualStableShortCubicCartesianIso (U := T) A' B' h')) =
      D_F.inv.trans ((v.cartesian k₀ (cartesianStableFamily (F A B h) j₀).prestable.section_eq
        (cartesianStableFamily (G A' B' h') j₀).prestable.section_eq).trans D_G.hom) := by
  let : Algebra S T := φ.toAlgebra
  have hd : (actualWeierstrassCompositeAlgebra R S T : Algebra R T) = direct :=
    actualWeierstrassCompositeAlgebra_eq_of_ringHom R S T φ hφ
  subst direct
  exact actualStableShortCubicCartesianArrow_naturality A B A' B' h h' u

end ExplicitScalar

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
