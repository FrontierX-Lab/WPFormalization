import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameLifts

/-! The base case of Artin lifting, over a ring isomorphic to its residue field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.SocleCover

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A K ι : Type} [CommRing A] [CommRing K]
    {q : X ⟶ Spec (CommRingCat.of A)} {r : Z ⟶ Spec (CommRingCat.of K)}
    {P : Coordinates Z} {d : ι → ℕ} {o : ι}

private theorem inverse_app (i : Z ⟶ X) [IsIso i] (U : Z.Opens) (x : Γ(Z, U))
    (h : U ≤ i ⁻¹ᵁ (inv i ⁻¹ᵁ U)) :
    i.appLE _ U h ((inv i).app U x) = x := by
  have he := Scheme.Hom.appLE_comp_appLE i (inv i) U _ U le_rfl h
  have ih (f : Z ⟶ Z) (hf : f = 𝟙 _) (k : U ≤ f ⁻¹ᵁ U) :
      f.appLE U U k = 𝟙 _ := by
    subst f
    exact (Scheme.Hom.appLE_eq_app (𝟙 Z) (U := U)).trans (Scheme.Hom.id_app _)
  rw [(inv i).appLE_eq_app, ih _ (IsIso.hom_inv_id i)] at he
  exact ConcreteCategory.congr_hom he x

private theorem iso_difference (i : X ⟶ Z) [IsIso i] (h : Difference P.g P.V 1) :
    Difference (P.restrict i).g (P.restrict i).V 1 := by
  intro z
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso (i.app (P.U ⊓ P.V))).2 z
  obtain ⟨x, y, hxy⟩ := h w
  refine ⟨i.app P.U x, i.app P.V y, ?_⟩
  rw [← hxy, map_sub, map_mul, map_pow, left, right, app_res, app_res, app_res]
  rfl

theorem lift_iso {i : Z ⟶ X} {a : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)}
    [IsIso a] (h : IsPullback i r q a) (B : AffineFrame r P d o) (hD : Difference P.g P.V 1) :
    ∃ (T : Coordinates X) (E : AffineFrame q T d o), Reduces i B E ∧ Difference T.g T.V 1 := by
  let _ := h.isIso_fst_of_isIso
  have H : IsPullback (inv i) q r (inv a) := IsPullback.of_horiz_isIso ⟨by
    apply (cancel_mono a).mp
    rw [Category.assoc, ← h.w, IsIso.inv_hom_id_assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]⟩
  have hpre (U : Z.Opens) : i ⁻¹ᵁ (inv i ⁻¹ᵁ U) = U := by
    rw [← Scheme.Hom.comp_preimage, IsIso.hom_inv_id]
    rfl
  refine ⟨P.restrict (inv i), B.baseChange H, ?_, iso_difference (inv i) hD⟩
  exact ⟨⟨hpre _, hpre _, inverse_app i P.U P.g _, inverse_app i P.V P.f _⟩,
    fun j => inverse_app i P.U (B.x j) _, fun j => inverse_app i P.V (B.y j) _⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
