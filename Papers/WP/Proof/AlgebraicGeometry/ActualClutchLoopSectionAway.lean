import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopSectionChart

/-! Exactness of the residue sequence off the identified point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

local notation "D" => (P.f.equalizer P.l)
local notation "p" => Spec.algebraMap D P.ring
local notation "z" => actualPinchOriginResidue P.f P.l

open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite

theorem away_app {U : P.Y.Opens} (hU : IsAffineOpen U) (h : P.origin ∉ U) :
    IsIso (P.m.app U) := by
  let _ := P.finite
  have hm : IsIso (P.m ∣_ P.w.opensRange) := by
    apply (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
      (morphismRestrictOpensRange P.m P.w)).mpr
    change IsIso (pullback.snd P.m P.w)
    rw [← P.local_id.isoPullback_inv_snd]
    infer_instance
  have hu : U ≤ P.w.opensRange := by
    intro x hx
    exact (P.mem_off x).mpr fun he => h (he ▸ hx)
  have he : P.w.opensRange.ι ''ᵁ (P.w.opensRange.ι ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hu]
  apply (isIso_morphismRestrict_iff_isIso_app P.m hU).mp
  rw [← he]
  apply (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    (morphismRestrictRestrict P.m P.w.opensRange (P.w.opensRange.ι ⁻¹ᵁ U))).mp
  change IsIso _
  infer_instance

theorem away_exact {U : P.Y.Opens} (hU : IsAffineOpen U) (h : P.origin ∉ U) :
    sectionExact P.pull P.jump U := by
  let _ := P.away_app hU h
  have hs : Subsingleton Γ(pt K,P.base ⁻¹ᵁ U) := ⟨fun s t => by
    apply (pt K).IsSheaf.section_ext
    intro x hx
    rw [Subsingleton.elim x (o)] at hx
    exact False.elim (h hx)⟩
  have hb : Function.Bijective (P.pull.hom.app (op U)) := by
    have he : ⇑(P.pull.hom.app (op U)) = ⇑(P.m.app U) :=
      funext (actualGroundStructurePushforwardUnit_app P.d P.m U)
    rw [he]
    exact (asIso (P.m.app U)).commRingCatIsoToRingEquiv.bijective
  refine ⟨hb.injective,fun s => ⟨fun _ => hb.surjective s,fun _ => ?_⟩,?_⟩
  · exact hs.elim _ _
  exact fun s => ⟨0,hs.elim _ _⟩

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
