import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineAffineChanges
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity

/-! Every three different actual rational point morphisms on the original
projective line have the unique original projective normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MvPolynomial
open WP.AlgebraicGeometry WP.Geometry WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveBranchCover

namespace WP.Geometry.ProjectiveLineSpecialPoints

variable (K : Type) [Field K]

@[reassoc] private theorem projectiveLine_flip_ground :
    (flipIso K).hom ≫ lineStructureMorphism K = lineStructureMorphism K := by
  change Proj.map (flipGraded K) _ ≫
      (Proj.toSpecZero (lineGrading K) ≫ Spec.map _) = _
  rw [← Category.assoc, proj_map_toSpecZero, Category.assoc, ← Spec.map_comp]
  apply congrArg (Proj.toSpecZero (lineGrading K) ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  apply Subtype.ext
  exact (flipPolynomial K).commutes c

private theorem projectiveLine_affineZero_flip :
    affinePoint K 0 ≫ (flipIso K).hom = infinityPoint K := by
  rw [affinePoint, Category.assoc, infinityPoint, ProjectiveLineInfinity.embedding_eq_alternate]
  rfl

private theorem exists_lineIso_move_infinity
    (p : Spec (CommRingCat.of K) ⟶ projectiveLine K)
    (hp : p ≫ lineStructureMorphism K = 𝟙 _) :
    ∃ e : projectiveLine K ≅ projectiveLine K,
      e.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧
      p ≫ e.hom = infinityPoint K := by
  rcases fieldPoint_eq_affine_or_infinity K p hp with ⟨c,hc⟩ | h
  · let e := lineAffineIso K 1 (-c) one_ne_zero
    refine ⟨e.trans (flipIso K), ?_, ?_⟩
    · change (lineAffineMorphism K 1 (-c) one_ne_zero ≫ (flipIso K).hom) ≫ _ = _
      rw [Category.assoc, projectiveLine_flip_ground, lineAffineMorphism_ground]
    · change p ≫ lineAffineMorphism K 1 (-c) one_ne_zero ≫ (flipIso K).hom = _
      rw [← Category.assoc, hc, affinePoint_lineAffineMorphism, one_mul, add_neg_cancel,
        projectiveLine_affineZero_flip]
  · exact ⟨Iso.refl _, by simp, by simpa using h⟩

/-- The unique isomorphism over the original field taking the given
ordered distinct sections to the actual ordered points 0, 1 and infinity. -/
theorem original_projectiveLine_three_point_normalization
    (s : Fin 3 → (Spec (CommRingCat.of K) ⟶ projectiveLine K))
    (hs : ∀ i, s i ≫ lineStructureMorphism K = 𝟙 _) (hDistinct : Function.Injective s) :
    ∃! e : projectiveLine K ≅ projectiveLine K,
      e.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧
      ∀ i, s i ≫ e.hom = specialPoint K i := by
  obtain ⟨e,hE,hInf⟩ := exists_lineIso_move_infinity K (s 2) (hs 2)
  have hOver (i : Fin 3) : (s i ≫ e.hom) ≫ lineStructureMorphism K = 𝟙 _ := by
    rw [Category.assoc,hE,hs]
  have hFinite (i : Fin 3) (hi : i ≠ 2) : ∃ x, s i ≫ e.hom = affinePoint K x := by
    apply (fieldPoint_eq_affine_or_infinity K _ (hOver i)).resolve_right
    intro h
    exact hi (hDistinct ((cancel_mono e.hom).mp (h.trans hInf.symm)))
  obtain ⟨x₀,h₀⟩ := hFinite 0 (by decide)
  obtain ⟨x₁,h₁⟩ := hFinite 1 (by decide)
  have hNe : x₁ - x₀ ≠ 0 := by
    intro h
    have hEq := sub_eq_zero.mp h
    rw [hEq] at h₁
    exact (by decide : (0 : Fin 3) ≠ 1)
      (hDistinct ((cancel_mono e.hom).mp (h₀.trans h₁.symm)))
  let a := (x₁-x₀)⁻¹
  let b := -(a*x₀)
  let hA : a ≠ 0 := inv_ne_zero hNe
  let E := e.trans (lineAffineIso K a b hA)
  have hEGround : E.hom ≫ lineStructureMorphism K = lineStructureMorphism K := by
    change (e.hom ≫ lineAffineMorphism K a b hA) ≫ _ = _
    rw [Category.assoc,lineAffineMorphism_ground,hE]
  have hZero : s 0 ≫ E.hom = specialPoint K 0 := by
    change s 0 ≫ e.hom ≫ lineAffineMorphism K a b hA = affinePoint K 0
    rw [← Category.assoc,h₀,affinePoint_lineAffineMorphism]
    simp [b]
  have hOne : s 1 ≫ E.hom = specialPoint K 1 := by
    have h : a*x₁ + b = 1 := by
      change (x₁-x₀)⁻¹*x₁ + -((x₁-x₀)⁻¹*x₀) = 1
      rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ hNe]
    change s 1 ≫ e.hom ≫ lineAffineMorphism K a b hA = affinePoint K 1
    rw [← Category.assoc,h₁,affinePoint_lineAffineMorphism,h]
  have hInfinity : s 2 ≫ E.hom = specialPoint K 2 := by
    change s 2 ≫ e.hom ≫ lineAffineMorphism K a b hA = infinityPoint K
    rw [← Category.assoc,hInf,infinityPoint_lineAffineMorphism]
  have hMarks (i : Fin 3) : s i ≫ E.hom = specialPoint K i :=
    Fin.cases hZero (Fin.cases hOne (Fin.cases hInfinity fun j => j.elim0)) i
  refine ⟨E,⟨hEGround,hMarks⟩,?_⟩
  rintro F ⟨hF,hFM⟩
  let D := E.symm.trans F
  have hD : D.hom ≫ lineStructureMorphism K = lineStructureMorphism K := by
    change (E.inv ≫ F.hom) ≫ _ = _
    rw [Category.assoc,hF]
    exact (congrArg (E.inv ≫ ·) hEGround.symm).trans (E.inv_hom_id_assoc _)
  have hDM (i : Fin 3) : specialPoint K i ≫ D.hom = specialPoint K i := by
    change specialPoint K i ≫ E.inv ≫ F.hom = _
    calc
      _ = (s i ≫ E.hom) ≫ E.inv ≫ F.hom :=
        congrArg (· ≫ E.inv ≫ F.hom) (hMarks i).symm
      _ = _ := by rw [Category.assoc,E.hom_inv_id_assoc,hFM]
  have hId : D = Iso.refl _ :=
    ProjectiveLineRigidity.three_point_rigidity K D hD (hDM 0) (hDM 1) (hDM 2)
  apply Iso.ext
  calc
    F.hom = E.hom ≫ D.hom := by simp [D]
    _ = E.hom := by simp [hId]

end WP.Geometry.ProjectiveLineSpecialPoints
