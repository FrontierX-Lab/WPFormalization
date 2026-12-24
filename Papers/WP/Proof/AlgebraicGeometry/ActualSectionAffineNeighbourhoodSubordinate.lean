import Papers.WP.Proof.AlgebraicGeometry.ActualSectionAffineNeighbourhood
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! An actual section's adapted affine neighbourhood subordinate to a given affine base open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- The original affine section neighbourhood can be chosen so its actual
inverse image lies inside a specified affine neighbourhood in the base. -/
theorem actualSection_affineNeighbourhood_subordinate
    {X Y : Scheme.{0}} [Y.IsSeparated] (f : X ⟶ Y) (σ : Y ⟶ X) [IsClosedImmersion σ]
    (hσ : σ ≫ f = 𝟙 Y) (V : Y.affineOpens) (y : Y) (hy : y ∈ V.val) :
    ∃ U : X.affineOpens, σ y ∈ U.val ∧ U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val) ∧ σ ⁻¹ᵁ U.val ≤ V.val := by
  obtain ⟨U, hyU, hU⟩ := actualSection_affineNeighbourhood_exists f σ hσ y
  let W := σ ⁻¹ᵁ U.val
  let W' := W ⊓ V.val
  let v := Y.homOfLE (show W' ≤ W from inf_le_left)
  let q := f.resLE W U.val hU
  let t := σ ∣_ U.val
  have hqt : t ≫ q = 𝟙 W.toScheme := by
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, morphismRestrict_ι,
      Category.assoc, hσ, Category.comp_id, Category.id_comp]
  let X' := pullback q v
  let : IsAffine U.val.toScheme := U.property
  let : IsAffine W.toScheme := U.property.preimage σ
  let : IsAffine W'.toScheme := (U.property.preimage σ).inf V.property
  let : IsAffine X' := inferInstanceAs (IsAffine (pullback q v))
  let a := pullback.fst q v ≫ U.val.ι
  let p := pullback.snd q v
  let s := pullback.lift (v ≫ t) (𝟙 W'.toScheme) (by rw [Category.assoc, hqt, Category.comp_id, Category.id_comp])
  have hq : q ≫ W.ι = U.val.ι ≫ f := Scheme.Hom.resLE_comp_ι f hU
  have ha : a ≫ f = p ≫ W'.ι := by
    change (pullback.fst q v ≫ U.val.ι) ≫ f = pullback.snd q v ≫ W'.ι
    rw [Category.assoc, ← hq, ← Category.assoc, pullback.condition, Category.assoc,
      Scheme.homOfLE_ι]
  have hs : s ≫ a = W'.ι ≫ σ := by
    change s ≫ pullback.fst q v ≫ U.val.ι = _
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, Scheme.homOfLE_ι]
  let : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.fst q v ≫ U.val.ι))
  let U' : X.affineOpens := ⟨a.opensRange, isAffineOpen_opensRange a⟩
  refine ⟨U', ?_, ?_, ?_⟩
  · let z : W'.toScheme := ⟨y, ⟨hyU, hy⟩⟩
    exact ⟨s z, congrArg (fun g : W'.toScheme ⟶ X => g z) hs⟩
  · rintro x ⟨z, rfl⟩
    change σ (f (a z)) ∈ a.opensRange
    refine ⟨s (p z), ?_⟩
    rw [← Scheme.Hom.comp_apply, hs]
    exact congrArg (fun g : X' ⟶ Y => σ (g z)) ha.symm
  · intro y' hy'
    obtain ⟨z, hz⟩ := hy'
    have h : f (a z) = (p z).val := congrArg (fun g : X' ⟶ Y => g z) ha
    rw [hz, ← Scheme.Hom.comp_apply, hσ] at h
    change y' = (p z).val at h
    rw [h]
    exact (p z).property.2

end WP.AlgebraicGeometry
