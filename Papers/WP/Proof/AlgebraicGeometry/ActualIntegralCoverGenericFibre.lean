import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverComparison

/-! Relative normalization recovers the original generic fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {R K : Type} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X Y D N : Scheme.{0}}

local notation "V" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap R K

set_option maxHeartbeats 1300000 in
-- Verify the comparison by the preimages of the affine opens of the target model.
theorem generic_fibre {u : Y ⟶ D} {q : Y ⟶ k} {p : D ⟶ V}
    (h : IsPullback u q p (η)) (f : X ⟶ Y) [IsIntegralHom f]
    (F : X ⟶ D) [IsAffineHom F] (hF : f ≫ u = F) :
    IsPullback F.toNormalization (f ≫ q) (F.fromNormalization ≫ p) (η) := by
  have : IsAffineHom u := MorphismProperty.of_isPullback h.flip
    (show IsAffineHom (η) by infer_instance)
  let t := F.fromNormalization ≫ p
  let r := pullback.fst t (η)
  let s := pullback.snd t (η)
  have hn : IsPullback r s t (η) := IsPullback.of_hasPullback _ _
  have he : F.toNormalization ≫ t = (f ≫ q) ≫ η := by
    dsimp only [t]
    rw [← Category.assoc, F.toNormalization_fromNormalization, ← hF, Category.assoc, h.w,
      Category.assoc]
  let δ := pullback.lift F.toNormalization (f ≫ q) he
  have hδ : δ ≫ r = F.toNormalization := pullback.lift_fst _ _ _
  have hδ' : δ ≫ s = f ≫ q := pullback.lift_snd _ _ _
  have : IsAffineHom r := MorphismProperty.of_isPullback hn.flip
    (show IsAffineHom (η) by infer_instance)
  have : IsAffineHom δ := by
    have : IsAffineHom (δ ≫ r) := by rw [hδ]; infer_instance
    exact IsAffineHom.of_comp _ r
  have hIso : IsIso δ := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
      (P := MorphismProperty.isomorphisms _) fun x => ?_
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
      (show F.fromNormalization (r x) ∈ (⊤ : D.Opens) from trivial)
    refine ⟨r ⁻¹ᵁ F.fromNormalization ⁻¹ᵁ U, hx, ?_⟩
    apply (isIso_morphismRestrict_iff_isIso_app δ
      ((hU.preimage F.fromNormalization).preimage r)).mpr
    exact comparison_app h f F hF hn δ hδ U hU
  have e := IsPullback.of_horiz_isIso
    (show CommSq δ (δ ≫ s) s (𝟙 _) from ⟨(Category.comp_id _).symm⟩)
  have e' : IsPullback (δ ≫ r) (δ ≫ s) t (η) := by
    simpa only [Category.id_comp] using e.paste_horiz hn
  rw [hδ, hδ'] at e'
  exact e'

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
