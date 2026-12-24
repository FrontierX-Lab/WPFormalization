import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExceptionalFibre
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpandedCoefficientBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedEtaleNodeExpansion

/-! The actual exceptional projective line survives coefficient specialization and the marked chart pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B K : Type} [CommRing B] [Field K] (u v : B) (f : B →+* K)

private def markedFieldPoint :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (OriginalRing u v)) :=
  Spec.map (CommRingCat.ofHom (f.comp (originalMark u v).toRingHom))

private theorem zeroExceptionalFibre {s t : K} (hₛ : s = 0) (hₜ : t = 0) :
    ∃ j : projectiveLine K ⟶ expandedCurve s t,
      IsPullback j (NonzeroProjectiveLine.lineStructureMorphism K) (contraction s t)
        (Spec.map (CommRingCat.ofHom (originalMark s t).toRingHom)) ∧
      affinePoint K 1 ≫ j = expandedMark s t := by
  subst s t
  exact ⟨exceptionalInclusion K, exceptionalFibre_isPullback K, exceptionalInclusion_one K⟩

/-- After any coefficient field specialization at which both original node coordinates
vanish, the actual contraction fibre over the chosen point is the marked projective line. -/
theorem exceptionalFibre_fieldChange (hᵤ : f u = 0) (hᵥ : f v = 0) :
    ∃ j : projectiveLine K ⟶ expandedCurve u v,
      IsPullback j (NonzeroProjectiveLine.lineStructureMorphism K) (contraction u v)
        (markedFieldPoint u v f) ∧
      affinePoint K 1 ≫ j = Spec.map (CommRingCat.ofHom f) ≫ expandedMark u v := by
  obtain ⟨j, h, hm⟩ := zeroExceptionalFibre hᵤ hᵥ
  let c := expandedCoefficientChange f u v
  have hw : Spec.map (CommRingCat.ofHom (originalMark (f u) (f v)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (R := OriginalRing u v) (S := OriginalRing (f u) (f v))
      (originalCoefficientChange f u v)) = markedFieldPoint u v f := by
    rw [markedFieldPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      originalMark_coefficientChange]
  have hp := h.paste_horiz (expandedCoefficientChange_contraction_isPullback f u v)
  rw [hw] at hp
  exact ⟨j ≫ c, hp, by rw [← Category.assoc, hm, expandedCoefficientChange_mark]⟩

variable {Z : Scheme.{0}}
  (e : Z ⟶ Spec (CommRingCat.of (OriginalRing u v)))
  (σ : Spec (CommRingCat.of B) ⟶ Z)
  (hσ : σ ≫ e = Spec.map (CommRingCat.ofHom (originalMark u v).toRingHom))

/-- The same pointed projective line is the actual exceptional contraction fibre on a
chosen chart, with its distinguished point equal to the original lifted smooth mark. -/
theorem expandedEtaleChart_exceptionalFibre (hᵤ : f u = 0) (hᵥ : f v = 0) :
    ∃ j : projectiveLine K ⟶ expandedEtaleChart u v e,
      IsPullback j (NonzeroProjectiveLine.lineStructureMorphism K)
        (expandedEtaleChart_toOriginal u v e) (Spec.map (CommRingCat.ofHom f) ≫ σ) ∧
      affinePoint K 1 ≫ j =
        Spec.map (CommRingCat.ofHom f) ≫ expandedEtaleChart_mark u v e σ hσ := by
  obtain ⟨j, hj, hm⟩ := exceptionalFibre_fieldChange u v f hᵤ hᵥ
  let t := Spec.map (CommRingCat.ofHom f) ≫ σ
  let l := NonzeroProjectiveLine.lineStructureMorphism K
  have ht : t ≫ e = markedFieldPoint u v f := by
    dsimp only [t]
    rw [Category.assoc, hσ, markedFieldPoint, ← Spec.map_comp]
    rfl
  let h := IsPullback.of_hasPullback (contraction u v) e
  let j' := h.lift j (l ≫ t) (by rw [Category.assoc, ht]; exact hj.w)
  have hj₁ : j' ≫ pullback.fst (contraction u v) e = j := h.lift_fst _ _ _
  have hj₂ : j' ≫ expandedEtaleChart_toOriginal u v e = l ≫ t := h.lift_snd _ _ _
  have hw : IsPullback (j' ≫ pullback.fst (contraction u v) e) l (contraction u v) (t ≫ e) := by
    rw [hj₁, ht]
    exact hj
  refine ⟨j', hw.of_right hj₂ h, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, hj₁, hm, Category.assoc]
    exact congrArg (Spec.map (CommRingCat.ofHom f) ≫ ·) (pullback.lift_fst _ _ _).symm
  · have hl : affinePoint K 1 ≫ l = 𝟙 _ := by
      change (Spec.map (CommRingCat.ofHom (Polynomial.aeval (1 : K) :
        Polynomial K →ₐ[K] K).toRingHom) ≫ NonzeroProjectiveLine.linePolynomialChart K false) ≫ l = _
      rw [Category.assoc, NonzeroProjectiveLine.linePolynomialChart_ground K false,
        ← Spec.map_comp, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      exact RingHom.ext (Polynomial.aeval (1 : K)).commutes
    change (affinePoint K 1 ≫ j') ≫ expandedEtaleChart_toOriginal u v e =
      (Spec.map (CommRingCat.ofHom f) ≫ expandedEtaleChart_mark u v e σ hσ) ≫
        expandedEtaleChart_toOriginal u v e
    rw [Category.assoc, hj₂, ← Category.assoc (affinePoint K 1), hl, Category.id_comp,
      Category.assoc, expandedEtaleChart_mark_contract]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
