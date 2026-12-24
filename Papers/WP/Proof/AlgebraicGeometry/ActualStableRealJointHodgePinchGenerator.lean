import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchAlong

/-! Pullback of the conormal generator through the actual affine normalization. -/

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
open WP.Geometry.GlobalConormal WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked
variable {A : Type} [CommRing A] [Algebra K A]

variable (ε : A →ₐ[K] K) (η : B →ₐ[K] K) (r : A →ₐ[K] B)
  (h : sectionMap η ≫ Spec.map (CommRingCat.ofHom r.toRingHom) = sectionMap ε)

local notation "φ" => Spec.map (CommRingCat.ofHom r.toRingHom)

def cotangentSection (x : RingHom.ker ε.toRingHom) :=
  sectionImage (sectionMap ε) (generator ε x)

private theorem unscale {X : Scheme.{0}} {M : X.Modules} (s : unit X ⟶ M)
    (a : Γ(X, ⊤)) (ha : a = 1) : Scalars.multiply X a ≫ s = s := by
  rw [ha,Scalars.multiply_one,Category.id_comp]

private theorem remove_identity {X Y S : Scheme.{0}} (a : S ⟶ X) (b : S ⟶ Y)
    (u : Y ⟶ X) (l : b ≫ u = a) (v : unit S ⟶ conormal a) :
    v ≫ along a b u l =
      sectionImage (𝟙 S) v ≫ conormalMap a b u (𝟙 S) (l.trans (Category.id_comp _).symm) := by
  rw [id_image,Category.assoc]
  rfl

include h in
theorem affine_gen (x : RingHom.ker ε.toRingHom) (y : RingHom.ker η.toRingHom) (e : r x = y) :
    cotangentSection ε x ≫ along (sectionMap ε) (sectionMap η) (φ) h =
      cotangentSection η y :=
  (remove_identity _ _ _ h _).trans
    ((conormal_scaled ε η r.toRingHom (𝟙 _) (h.trans (Category.id_comp _).symm)
      x y 1 (e.trans (one_mul _).symm)).trans
        (unscale _ _ (by rw [map_one,map_one])))

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
