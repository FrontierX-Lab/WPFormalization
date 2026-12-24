import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointOriginalShortChartGlue
import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalCartierPointChart

/-! Glue the original affine finite and marked coordinates to the genuine short cubic Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization TopologicalSpace
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] (A B : R) {X : Scheme.{0}}

/-- The scheme map attached to original open sections of coefficients in an affine chart. -/
def fromOriginalOpenSections (O : X.Opens) {T : Type} [CommRing T] (f : T →+* Γ(X, O)) :
    O.toScheme ⟶ Spec (CommRingCat.of T) :=
  O.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f ≫ O.topIso.inv)

theorem fromOriginalOpenSections_restrict {O W : X.Opens} (h : W ≤ O)
    {T : Type} [CommRing T] (f : T →+* Γ(X, O)) :
    X.homOfLE h ≫ fromOriginalOpenSections O f =
      fromOriginalOpenSections W ((actualPoleRestrict h).hom.comp f) := by
  unfold fromOriginalOpenSections
  rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp]
  congr 2
  rw [Category.assoc, actualPoleRestrict_appTop, ← Category.assoc]
  rfl

theorem fromOriginalOpenSections_comp (O : X.Opens) {S T : Type} [CommRing S] [CommRing T]
    (f : T →+* Γ(X, O)) (g : S →+* T) :
    fromOriginalOpenSections O (f.comp g) =
      fromOriginalOpenSections O f ≫ Spec.map (CommRingCat.ofHom g) := by
  unfold fromOriginalOpenSections
  rw [Category.assoc, ← Spec.map_comp, ← Category.assoc]
  rfl

private abbrev overlapIntoCurve : Spec (CommRingCat.of (markAffineOverlapRing R A B)) ⟶
    projectiveCurve R A B :=
  Proj.awayι (grading R A B) (markAffineOverlapElement R A B)
    (SetLike.mul_mem_graded (variableClass_degree_one R A B 1) (variableClass_degree_one R A B 2))
    (show 0 < (1 : ℕ) + 1 from by decide)

private theorem markOverlap_intoCurve :
    Spec.map (CommRingCat.ofHom (markIntoAffineOverlap R A B)) ≫ intoCurve R A B 1 =
      overlapIntoCurve R A B :=
  Proj.SpecMap_awayMap_awayι (grading R A B) (variableClass_degree_one R A B 1) Nat.zero_lt_one
    (variableClass_degree_one R A B 2) rfl

private theorem affineOverlap_intoCurve :
    Spec.map (CommRingCat.ofHom (affineIntoMarkOverlap R A B)) ≫ intoCurve R A B 2 =
      overlapIntoCurve R A B := by
  exact Proj.SpecMap_awayMap_awayι (grading R A B)
    (variableClass_degree_one R A B 2) Nat.zero_lt_one
    (variableClass_degree_one R A B 1) (mul_comm _ _)

set_option maxHeartbeats 850000 in
-- The two inverse-image opens are compared using the actual pullback projections.
/-- The original chart maps glue whenever they factor on the actual overlap
through the homogeneous localization of the same projective cubic. -/
theorem exists_actualOriginalShortProjectiveMorphism (P V : X.Opens) (hCover : P ⊔ V = ⊤)
    (fY : chartRing R A B 1 →+* Γ(X, P)) (fZ : chartRing R A B 2 →+* Γ(X, V))
    (θ : markAffineOverlapRing R A B →+* Γ(X, P ⊓ V))
    (hY : θ.comp (markIntoAffineOverlap R A B) =
      (actualPoleRestrict (show P ⊓ V ≤ P from inf_le_left)).hom.comp fY)
    (hZ : θ.comp (affineIntoMarkOverlap R A B) =
      (actualPoleRestrict (show P ⊓ V ≤ V from inf_le_right)).hom.comp fZ) :
    ∃ F : X ⟶ projectiveCurve R A B,
      P.ι ≫ F = fromOriginalOpenSections P fY ≫ intoCurve R A B 1 ∧
      V.ι ≫ F = fromOriginalOpenSections V fZ ≫ intoCurve R A B 2 := by
  let W := P ⊓ V
  let a := fromOriginalOpenSections P fY ≫ intoCurve R A B 1
  let b := fromOriginalOpenSections V fZ ≫ intoCurve R A B 2
  have hOne : X.homOfLE (show W ≤ P from inf_le_left) ≫ a =
      fromOriginalOpenSections W θ ≫ overlapIntoCurve R A B := by
    change X.homOfLE (show W ≤ P from inf_le_left) ≫
      (fromOriginalOpenSections P fY ≫ intoCurve R A B 1) = _
    rw [← Category.assoc, fromOriginalOpenSections_restrict, ← hY,
      fromOriginalOpenSections_comp, Category.assoc, markOverlap_intoCurve]
  have hTwo : X.homOfLE (show W ≤ V from inf_le_right) ≫ b =
      fromOriginalOpenSections W θ ≫ overlapIntoCurve R A B := by
    change X.homOfLE (show W ≤ V from inf_le_right) ≫
      (fromOriginalOpenSections V fZ ≫ intoCurve R A B 2) = _
    rw [← Category.assoc, fromOriginalOpenSections_restrict, ← hZ,
      fromOriginalOpenSections_comp, Category.assoc, affineOverlap_intoCurve]
  have hMixed : (pullback.fst P.ι V.ι) ≫ a = (pullback.snd P.ι V.ι) ≫ b := by
    let J := isPullback_opens_inf P V
    apply (cancel_epi J.isoPullback.hom).mp
    rw [J.isoPullback_hom_fst_assoc, J.isoPullback_hom_snd_assoc]
    exact hOne.trans hTwo.symm
  let O : Bool → X.Opens := fun j => if j then V else P
  have hO : IsOpenCover O := IsOpenCover.mk (by simpa [iSup_bool_eq, O, sup_comm] using hCover)
  let C := X.openCoverOfIsOpenCover O hO
  let localMap : ∀ j : Bool, (O j).toScheme ⟶ projectiveCurve R A B
    | false => a
    | true => b
  have hCompatible (i j : Bool) : (pullback.fst (C.f i) (C.f j)) ≫ localMap i =
      (pullback.snd (C.f i) (C.f j)) ≫ localMap j := by
    cases i <;> cases j
    · exact congrArg (· ≫ a) ((cancel_mono P.ι).mp pullback.condition)
    · exact hMixed
    · change pullback.fst V.ι P.ι ≫ b = pullback.snd V.ι P.ι ≫ a
      apply (cancel_epi (pullbackSymmetry P.ι V.ι).hom).mp
      rw [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
      exact hMixed.symm
    · exact congrArg (· ≫ b) ((cancel_mono V.ι).mp pullback.condition)
  let F := C.glueMorphisms localMap hCompatible
  exact ⟨F, C.ι_glueMorphisms localMap hCompatible false,
    C.ι_glueMorphisms localMap hCompatible true⟩

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
