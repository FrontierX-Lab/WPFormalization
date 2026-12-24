import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitFibre

/-! Extend the principal equation on an affine open as an ideal sheaf on
the ambient scheme. Its elements are tested on the intersection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}
variable (U : X.affineOpens) (a : Γ(X, U.val))

def principalImage [QuasiCompact U.val.ι] : X.IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop (X := U.val.toScheme)
    (Ideal.span {U.val.topIso.inv a})).map U.val.ι

local notation "res" => openCoefficientRestriction

theorem principal_on [IsAffineHom U.val.ι] (V : X.affineOpens) (b : Γ(X, V.val)) :
    b ∈ (principalImage U a).ideal V ↔
      ∀ (W : X.Opens) (h : W ≤ U.val) (k : W ≤ V.val), res h a ∣ res k b := by
  let W := U.val.ι ''ᵁ U.val.ι ⁻¹ᵁ V.val
  have h : W ≤ U.val := U.val.ι_image_le _
  have k : W ≤ V.val := Set.image_preimage_subset _ _
  have hc : b ∈ (principalImage U a).ideal V ↔ res h a ∣ res k b := by
    rw [principalImage, Scheme.IdealSheafData.ideal_map_of_isAffineHom, Ideal.mem_comap,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton]
    rw [Scheme.Opens.ι_app, Scheme.Opens.toScheme_presheaf_map, Scheme.Opens.topIso_inv,
      ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [hc]
  refine ⟨fun d V' h' k' => ?_,fun e => e W h k⟩
  have ht : V' ≤ W := by
    intro x hx
    exact ⟨⟨x,h' hx⟩,k' hx,rfl⟩
  have hm := map_dvd (res ht) d
  unfold openCoefficientRestriction at *
  rwa [← RingHom.comp_apply, ← RingHom.comp_apply, ← CommRingCat.hom_comp,
    ← CommRingCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp] at hm

theorem principal_self [IsAffineHom U.val.ι] :
    (principalImage U a).ideal U = Ideal.span {a} := by
  ext b
  rw [principal_on, Ideal.mem_span_singleton]
  refine ⟨fun d => ?_,fun h _ e _ => map_dvd (res e) h⟩
  have he := d _ le_rfl le_rfl
  simpa [openCoefficientRestriction] using he

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
