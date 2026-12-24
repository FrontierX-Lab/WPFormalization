import Papers.WP.Proof.AlgebraicGeometry.ActualClutchProductBranches

/-! Coordinates of the schematic pushout of two smooth affine branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

open Opposite

theorem affine_square {A B K T : CommRingCat.{0}}
    {i : T ⟶ A} {j : T ⟶ B} {f : A ⟶ K} {g : B ⟶ K}
    (h : IsPushout (Spec.map f) (Spec.map g) (Spec.map i) (Spec.map j)) :
    IsPullback i j f g := by
  have he : i ≫ f = j ≫ g := Spec.map_injective (by rw [Spec.map_comp, Spec.map_comp, h.w])
  have hh : IsPushout f.op g.op i.op j.op :=
    IsPushout.of_map Scheme.Spec (by rw [← op_comp, ← op_comp, he]) h
  exact hh.unop.flip

variable {K A B T : Type} [Field K] [CommRing A] [CommRing B] [CommRing T]
    [Algebra K A] [Algebra K B] [Algebra K T]

variable (f : A →ₐ[K] K) (g : B →ₐ[K] K) (i : T →ₐ[K] A) (j : T →ₐ[K] B)

local notation "l" => actualSplitPinchLeft (D := B) f
local notation "r" => actualSplitPinchRight (B := A) g
local notation "U" => AlgHom.equalizer (l) (r)

theorem pinch_coordinate
    (h : IsPushout (Spec.map (CommRingCat.ofHom f.toRingHom))
      (Spec.map (CommRingCat.ofHom g.toRingHom)) (Spec.map (CommRingCat.ofHom i.toRingHom))
      (Spec.map (CommRingCat.ofHom j.toRingHom))) :
    ∃ e : T ≃ₐ[K] (U), ∀ x, (e x).val = (i x, j x) := by
  have hp := affine_square h
  have ht := hp.map (forget CommRingCat)
  let m := (i.prod j).codRestrict (U) (by
    intro x
    change f (i x) = g (j x)
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hp.w) x)
  have hm : Function.Bijective m := by
    constructor
    · intro x y he
      have e : (i x, j x) = (i y, j y) := congrArg Subtype.val he
      exact Types.ext_of_isPullback ht (congrArg Prod.fst e) (congrArg Prod.snd e)
    intro x
    obtain ⟨y, hy, hy'⟩ := Types.exists_of_isPullback ht x.val.1 x.val.2 x.property
    exact ⟨y, Subtype.ext (Prod.ext hy hy')⟩
  exact ⟨AlgEquiv.ofBijective m hm, fun _ => rfl⟩

set_option maxHeartbeats 1100000 in
-- Transport the node through the algebra equivalence, including the residue point.
theorem affine_node [SmoothOfRelativeDimension 1 (Spec.algebraMap K A)]
    [SmoothOfRelativeDimension 1 (Spec.algebraMap K B)]
    (h : IsPushout (Spec.map (CommRingCat.ofHom f.toRingHom))
      (Spec.map (CommRingCat.ofHom g.toRingHom)) (Spec.map (CommRingCat.ofHom i.toRingHom))
      (Spec.map (CommRingCat.ofHom j.toRingHom))) :
    Nonempty (NodeNeighbourhood (Spec.algebraMap K T)
      ((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom i.toRingHom))
        (IsLocalRing.closedPoint K))) := by
  obtain ⟨e, he⟩ := pinch_coordinate f g i j h
  let E : Spec (CommRingCat.of (U)) ≅ Spec (CommRingCat.of T) :=
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  have hE : E.hom ≫ Spec.algebraMap K T = Spec.algebraMap K (U) := by
    change Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.commutes))
  have hp : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom i.toRingHom) =
      Spec.map (CommRingCat.ofHom (actualPinchOriginResidue (l) (r)).toRingHom) ≫ E.hom := by
    change _ = _ ≫ Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change f (i x) = f (e x).val.1
    rw [he]
  rw [hp]
  obtain ⟨node⟩ := product_node f g
  exact ⟨NodeNeighbourhood.transport E (Spec.algebraMap K T) hE node⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch
