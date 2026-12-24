import Papers.WP.Proof.AlgebraicGeometry.ActualContractionAffineEtaleCover
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionAcyclicCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleExpansionContractionCoefficientChange

/-! The actual contraction after any base change has pointwise affine étale acyclic charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance actualContractionFibreChartRing {B : Type} [CommRing B] (u w : B) : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

variable {E X Y A T : Scheme.{0}} {c : E ⟶ X} {f : X ⟶ Y} {a : A ⟶ X} (t : T ⟶ Y)

/-- The original unchanged chart remains unchanged after any base change. -/
theorem actualContractionBaseChart_unchanged (ha : IsIso (pullback.snd c a)) :
    ActualContractionAcyclicChart (actualContractionBaseChange c f t) (actualContractionBaseChange a f t) := by
  let k := pullback.snd c a
  let : IsIso k := ha
  let k' := actualContractionBaseChange k (a ≫ f) t
  let H := actualContractionBaseChange_isPullback k (a ≫ f) t
  let : IsIso k' := MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) H inferInstance
  obtain ⟨j', H'⟩ := actualContractionBaseChange_chart_isPullback c f t
    (IsPullback.of_hasPullback c a) H (actualContractionBaseChange_fst a f t).symm
  apply actualContractionAcyclicChart_of_iso
  have hIso : IsIso (H'.isoPullback.hom ≫ pullback.snd (actualContractionBaseChange c f t) (actualContractionBaseChange a f t)) :=
    H'.isoPullback_hom_snd.symm ▸ inferInstanceAs (IsIso k')
  exact IsIso.of_isIso_comp_left H'.isoPullback.hom _

/-- After changing the point of the original coefficient base, the genuine
nodal model gives affine étale acyclic charts of the actual contraction. -/
theorem ActualContractionNodalModel.affineEtaleChartAt_baseChange
    [IsAffine A] [Etale a] (d : ActualContractionNodalModel c f a) (x : ↥(pullback (a ≫ f) t)) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ pullback f t) (z : Z),
      i z = actualContractionBaseChange a f t x ∧ IsAffine Z ∧ Etale i ∧ ActualContractionAcyclicChart (actualContractionBaseChange c f t) i := by
  let g := d.e ≫ relativeAffineNodeProjection (d.u * d.w)
  let W := pullback d.v t
  let q := pullback.fst d.v t
  let p := pullback.snd d.v t
  let Q := pullback g q
  let l := pullback.fst g q
  let k := pullback.snd g q
  have hQ : IsPullback l (k ≫ p) (a ≫ f) t := by
    rw [d.ground_eq, ← Category.assoc]
    exact ((IsPullback.of_hasPullback g q).flip.paste_horiz (IsPullback.of_hasPullback d.v t).flip).flip
  let J := hQ.isoPullback
  let y := J.inv x
  obtain ⟨j₀,z,hz⟩ := W.affineCover.exists_eq (k y)
  let i := W.affineCover.f j₀
  let ρ := (Spec.preimage (i ≫ q)).hom
  let n := Spec.map (CommRingCat.ofHom (originalCoefficientChange ρ d.u d.w))
  let m := pullback.fst d.e n
  let e := originalEtaleChartCoefficientChange ρ d.u d.w d.e
  let eBase := e ≫ relativeAffineNodeProjection (ρ d.u * ρ d.w)
  have hB := originalEtaleChartCoefficientChange_ground_isPullback ρ d.u d.w d.e
  have hρ : Spec.map (CommRingCat.ofHom ρ) = i ≫ q := Spec.map_preimage _
  rw [hρ] at hB
  let b := (IsPullback.of_hasPullback g q).lift m (eBase ≫ i)
    (hB.w.trans (Category.assoc eBase i q).symm)
  have hb₁ : b ≫ l = m := (IsPullback.of_hasPullback g q).lift_fst _ _ _
  have hbCart : IsPullback b eBase k i := hB.of_right' (IsPullback.of_hasPullback g q)
  let : IsOpenImmersion b := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hbCart.flip inferInstance
  obtain ⟨z', hz', _⟩ := Scheme.Pullback.exists_preimage_pullback (f := k) (g := i) y z hz.symm
  let v := hbCart.isoPullback.inv z'
  have hv : b v = y := by
    change (hbCart.isoPullback.inv ≫ b) z' = _
    rw [hbCart.isoPullback_inv_fst, hz']
  let a' := b ≫ J.hom ≫ actualContractionBaseChange a f t
  have ha' : a' v = actualContractionBaseChange a f t x := by
    change actualContractionBaseChange a f t (J.hom (b v)) = _
    rw [hv]
    change (J.inv ≫ J.hom ≫ actualContractionBaseChange a f t) x = _
    rw [Iso.inv_hom_id_assoc]
  have hGround : m ≫ a = a' ≫ pullback.fst f t := by
    have hJ : J.hom ≫ pullback.fst (a ≫ f) t = l := hQ.isoPullback_hom_fst
    change m ≫ a = (b ≫ J.hom ≫ actualContractionBaseChange a f t) ≫ pullback.fst f t
    rw [Category.assoc, Category.assoc, actualContractionBaseChange_fst, ← Category.assoc J.hom,
      hJ, ← Category.assoc, hb₁]
  let : Etale (actualContractionBaseChange a f t) := MorphismProperty.of_isPullback (P := @Etale)
    (actualContractionBaseChange_isPullback a f t) inferInstance
  let : Etale d.e := d.eEtale
  obtain ⟨j, hJ⟩ := expandedEtaleChartCoefficientChange_contraction_isPullback ρ d.u d.w d.e
  obtain ⟨j', hJ'⟩ := actualContractionBaseChange_chart_isPullback c f t d.contraction_pullback hJ hGround
  exact ⟨_, a', v, ha', inferInstance, inferInstance,
    actualContractionAcyclicChart_of_flatNode (ρ d.u) (ρ d.w) e j' hJ'⟩

/-- The original family contraction admits genuine affine étale acyclic
charts through every point after arbitrary base change. -/
theorem actualContractionBaseChange_affineEtaleAcyclicCover
    (H : ∀ x : X, ∃ (A : Scheme.{0}) (a : A ⟶ X) (z : A), a z = x ∧ IsAffine A ∧ Etale a ∧
      (IsIso (pullback.snd c a) ∨ Nonempty (ActualContractionNodalModel c f a)))
    (x : ↥(pullback f t)) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ pullback f t) (z : Z),
      i z = x ∧ IsAffine Z ∧ Etale i ∧ ActualContractionAcyclicChart (actualContractionBaseChange c f t) i := by
  obtain ⟨A, a, z, hz, hA, ha, hModel⟩ := H (pullback.fst f t x)
  let : IsAffine A := hA
  let : Etale a := ha
  let H := actualContractionBaseChange_isPullback a f t
  obtain ⟨z', _, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := pullback.fst f t) z x hz
  let y := H.isoPullback.inv z'
  have hy : actualContractionBaseChange a f t y = x := by
    change (H.isoPullback.inv ≫ actualContractionBaseChange a f t) z' = _
    rw [H.isoPullback_inv_snd, hz']
  rcases hModel with hIso | hNodal
  · obtain ⟨j, y', hy'⟩ := (pullback (a ≫ f) t).affineCover.exists_eq y
    let m := (pullback (a ≫ f) t).affineCover.f j
    let : Etale (actualContractionBaseChange a f t) := MorphismProperty.of_isPullback (P := @Etale) H inferInstance
    refine ⟨_, m ≫ actualContractionBaseChange a f t, y', ?_, inferInstance, inferInstance, ?_⟩
    · rw [Scheme.Hom.comp_apply, hy', hy]
    · intro Z _ i _
      have hM := actualContractionBaseChart_unchanged t hIso (i ≫ m)
      let P (b : Z ⟶ pullback f t) : Prop :=
        IsIso (pullback.snd (actualContractionBaseChange c f t) b).appTop ∧
          (letI := structureHasExt (pullback (actualContractionBaseChange c f t) b)
           Subsingleton ((structureAb (pullback (actualContractionBaseChange c f t) b)).H 1))
      exact Eq.mp (congrArg P (Category.assoc i m (actualContractionBaseChange a f t))) hM
  · obtain ⟨d⟩ := hNodal
    obtain ⟨Z, i, z, hz, hZ, hi, h⟩ := d.affineEtaleChartAt_baseChange t y
    exact ⟨Z, i, z, hz.trans hy, hZ, hi, h⟩

section Field

variable {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ Y)

/-- The actual field fibre of the unchanged original chart is still unchanged. -/
theorem actualContractionFibreChart_unchanged (ha : IsIso (pullback.snd c a)) :
    ActualContractionAcyclicChart (actualContractionBaseChange c f t)
      (actualContractionBaseChange a f t) :=
  actualContractionBaseChart_unchanged t ha

/-- The original nodal model yields actual acyclic charts over each field point. -/
theorem ActualContractionNodalModel.affineEtaleChartAt_fibre
    [IsAffine A] [Etale a] (d : ActualContractionNodalModel c f a)
    (x : ↥(pullback (a ≫ f) t)) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ pullback f t) (z : Z),
      i z = actualContractionBaseChange a f t x ∧ IsAffine Z ∧ Etale i ∧
        ActualContractionAcyclicChart (actualContractionBaseChange c f t) i :=
  d.affineEtaleChartAt_baseChange t x

/-- The original contraction has actual affine étale acyclic charts on each field fibre. -/
theorem actualContractionFibre_affineEtaleAcyclicCover
    (H : ∀ x : X, ∃ (A : Scheme.{0}) (a : A ⟶ X) (z : A), a z = x ∧ IsAffine A ∧ Etale a ∧
      (IsIso (pullback.snd c a) ∨ Nonempty (ActualContractionNodalModel c f a)))
    (x : ↥(pullback f t)) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ pullback f t) (z : Z),
      i z = x ∧ IsAffine Z ∧ Etale i ∧
        ActualContractionAcyclicChart (actualContractionBaseChange c f t) i :=
  actualContractionBaseChange_affineEtaleAcyclicCover t H x

end Field

end WP.AlgebraicGeometry.MarkedCurves
