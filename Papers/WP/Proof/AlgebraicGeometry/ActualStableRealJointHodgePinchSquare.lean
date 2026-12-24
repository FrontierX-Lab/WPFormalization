import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchMap

/-! The geometric pullback on each branch is the affine jet restriction in the pinching charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)

open StableReal.OneMarked
variable {A : Type} [CommRing A] [Algebra K A]
variable (ε : A →ₐ[K] K) (η : B →ₐ[K] K) (r : A →ₐ[K] B)
local notation "φ" => Spec.map (CommRingCat.ofHom r.toRingHom)

private theorem compose {D : Type*} [Category D] {X Y Z W U V : D}
    (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ W) (d : W ⟶ Z)
    (e : Z ⟶ U) (f : W ⟶ V) (g : V ⟶ U) (p : Y ⟶ U) (q : X ⟶ V)
    (h : a ≫ b = c ≫ d) (l : d ≫ e = f ≫ g) (hp : p = b ≫ e) (hq : q = c ≫ f) :
    a ≫ p = q ≫ g := by
  rw [hp,hq,← Category.assoc,h,Category.assoc,l,Category.assoc]

set_option maxHeartbeats 300000 in
-- Check that the two affine identifications are the native pullbacks.
theorem affine_square {X Y : Scheme.{0}} (a : k ⟶ X) (b : k ⟶ Y)
    [IsClosedImmersion a] [IsClosedImmersion b] (m : Y ⟶ X) (hm : b ≫ m = a)
    (j : pt A ⟶ X) (u : pt B ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion u]
    (e : sectionMap ε ≫ j = a) (l : sectionMap η ≫ u = b)
    (hu : u ≫ m = (φ) ≫ j) (hφ : sectionMap η ≫ (φ) = sectionMap ε)
    (hl : RingHom.ker ε.toRingHom ≤ (RingHom.ker η.toRingHom).comap r) :
    along a b m hm ≫ (openMark η u b l).hom =
      (openMark ε j a e).hom ≫ (tilde.functor (CommRingCat.of K)).map
        (ModuleCat.ofHom (Ideal.mapCotangent _ _ r hl)) := by
  exact compose (along a b m hm) (along b (sectionMap η) u l) (along a (sectionMap ε) j e)
    (along (sectionMap ε) (sectionMap η) (φ) hφ) (affineSectionConormalAssociatedIso η).hom
    (affineSectionConormalAssociatedIso ε).hom _ _ _
    (along_square a b (sectionMap ε) (sectionMap η) m j u (φ) hm e l hφ hu)
    (along_affine ε η r hφ hl) (openMark_read η u b l) (openMark_read ε j a e)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
