import Papers.WP.Proof.AlgebraicGeometry.ActualContractionFieldComplement

/-! The original field-fibre support is exactly its actual marked rational point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y T : Scheme.{0}} (f : X ⟶ Y) (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y)
  (t : T ⟶ Y)

/-- The original mark on an arbitrary Cartesian base change. -/
def actualContractionBaseChangedMark : T ⟶ pullback f t :=
  pullback.lift (t ≫ σ) (𝟙 _) (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])

/-- The new marked section and the original mark form their actual pullback square. -/
theorem actualContractionBaseChangedMark_isPullback :
    IsPullback t (actualContractionBaseChangedMark f σ hσ t) σ (pullback.fst f t) := by
  let s := actualContractionBaseChangedMark f σ hσ t
  have hS : s ≫ pullback.snd f t = 𝟙 _ := pullback.lift_snd _ _ _
  have hrect : IsPullback t (s ≫ pullback.snd f t) (σ ≫ f) t := by
    rw [hS, hσ]
    exact IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  exact IsPullback.of_bot hrect (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback f t)

/-- The pulled-back support is the literal range of the actual section. -/
theorem actualContractionBaseChangedMark_mem_support_iff [IsClosedImmersion σ]
    (x : ↥(pullback f t)) :
    pullback.fst f t x ∈ (σ.ker.support : Set X) ↔
      x ∈ Set.range (actualContractionBaseChangedMark f σ hσ t) := by
  have h := actualContractionBaseChangedMark_isPullback f σ hσ t
  rw [Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := σ) (g := pullback.fst f t) y x hy
    refine ⟨h.isoPullback.inv z,?_⟩
    change (h.isoPullback.inv ≫ actualContractionBaseChangedMark f σ hσ t) z = _
    rwa [h.isoPullback_inv_snd]
  · rintro ⟨y,rfl⟩
    exact ⟨t y,congrArg (fun g : T ⟶ X => g y) h.w⟩

section Field

variable {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ Y)

/-- The original point selected by the mark in the actual field fibre. -/
def actualContractionOriginalFieldMark : Spec (CommRingCat.of K) ⟶ pullback f t :=
  pullback.lift (t ≫ σ) (𝟙 _) (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])

/-- The field marking is the pullback of the original closed marking. -/
theorem actualContractionOriginalFieldMark_isPullback :
    IsPullback t (actualContractionOriginalFieldMark f σ hσ t) σ (pullback.fst f t) :=
  actualContractionBaseChangedMark_isPullback f σ hσ t

/-- The actual marked support in the original fibre contains exactly the
original rational marking. -/
theorem actualContractionOriginalFieldMark_mem_support_iff [IsClosedImmersion σ]
    (x : ↥(pullback f t)) :
    pullback.fst f t x ∈ (σ.ker.support : Set X) ↔
      x = actualContractionOriginalFieldMark f σ hσ t (IsLocalRing.closedPoint K) := by
  rw [actualContractionBaseChangedMark_mem_support_iff f σ hσ t x]
  constructor
  · rintro ⟨y,rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint K)]
    rfl
  · intro hx
    exact ⟨IsLocalRing.closedPoint K,hx.symm⟩

end Field

end WP.AlgebraicGeometry.MarkedCurves
