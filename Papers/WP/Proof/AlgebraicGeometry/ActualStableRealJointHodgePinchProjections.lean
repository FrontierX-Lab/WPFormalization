import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchPair

/-! Both marked projections are induced by restricting equations to the two branches. -/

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

local notation "F" => tilde.functor (CommRingCat.of K)
variable (f g : B →ₐ[K] K) (h : f ≠ g)

local notation "J" => RingHom.ker (AlgHom.toRingHom (actualPinchOriginResidue f g))
local notation "L" => RingHom.ker f.toRingHom
local notation "M" => RingHom.ker g.toRingHom

theorem aug_left : (J) ≤ (L).comap (f.equalizer g).val := by
  rw [← actualPinchOriginIdeal_eq_ker]
  exact fun _ h => h.1

theorem aug_right : (J) ≤ (M).comap (f.equalizer g).val := by
  rw [← actualPinchOriginIdeal_eq_ker]
  exact fun _ h => h.2

local notation "U" => ModuleCat.of K (Ideal.Cotangent (L))
local notation "V" => ModuleCat.of K (Ideal.Cotangent (M))

set_option maxHeartbeats 1000000 in
-- Move the source to an arbitrary presentation of the same conductor.
private def pinchTransport (h : f ≠ g)
    (I : Ideal (f.equalizer g)) (e : actualPinchOriginIdeal f g = I) :
    (F).obj (ModuleCat.of K I.Cotangent) ≅ (F).obj (U) ⊞ (F).obj (V) := by
  rw [← e]
  exact (F).mapIso (UniversalSmoothing.GRR.Pinch.split f g h).toModuleIso ≪≫ pairSheaf (U) (V)

private theorem pinchTransport_fst (I : Ideal (f.equalizer g)) (e : actualPinchOriginIdeal f g = I)
    (l : I ≤ (L).comap (f.equalizer g).val) :
    (pinchTransport f g h I e).hom ≫ biprod.fst =
      (F).map (ModuleCat.ofHom (Ideal.mapCotangent I (L) (f.equalizer g).val l)) := by
  subst I
  change ((F).mapIso (UniversalSmoothing.GRR.Pinch.split f g h).toModuleIso ≪≫
    pairSheaf (U) (V)).hom ≫ biprod.fst = _
  rw [Iso.trans_hom,Category.assoc,pairSheaf_fst,Functor.mapIso_hom,← Functor.map_comp]
  rfl

theorem splitSheaf_fst :
    (splitSheaf f g h).hom ≫ biprod.fst =
      (F).map (ModuleCat.ofHom (Ideal.mapCotangent (J) (L) (f.equalizer g).val
        (aug_left f g))) :=
  pinchTransport_fst f g h _ (actualPinchOriginIdeal_eq_ker f g) (aug_left f g)

private theorem pinchTransport_snd (I : Ideal (f.equalizer g)) (e : actualPinchOriginIdeal f g = I)
    (l : I ≤ (M).comap (f.equalizer g).val) :
    (pinchTransport f g h I e).hom ≫ biprod.snd =
      (F).map (ModuleCat.ofHom (Ideal.mapCotangent I (M) (f.equalizer g).val l)) := by
  subst I
  change ((F).mapIso (UniversalSmoothing.GRR.Pinch.split f g h).toModuleIso ≪≫
    pairSheaf (U) (V)).hom ≫ biprod.snd = _
  rw [Iso.trans_hom,Category.assoc,pairSheaf_snd,Functor.mapIso_hom,← Functor.map_comp]
  rfl

theorem splitSheaf_snd :
    (splitSheaf f g h).hom ≫ biprod.snd =
      (F).map (ModuleCat.ofHom (Ideal.mapCotangent (J) (M) (f.equalizer g).val
        (aug_right f g))) :=
  pinchTransport_snd f g h _ (actualPinchOriginIdeal_eq_ker f g) (aug_right f g)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
