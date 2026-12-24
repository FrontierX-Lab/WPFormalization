import Papers.WP.Proof.AlgebraicGeometry.RelativeGroundStalkScalars

/-! A rational point gives the actual original residue-field identification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace WP.AlgebraicGeometry

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

private theorem rationalPoint_stalkRetract (q : X ⟶ Spec (CommRingCat.of K))
    (a : Spec (CommRingCat.of K) ⟶ X) (ha : a ≫ q = 𝟙 _) :
    (Scheme.stalkClosedPointTo a).hom.comp (groundStalkScalar q (a (closedPoint K))) = RingHom.id K := by
  have h : Spec.preimage (X.fromSpecStalk (a (closedPoint K)) ≫ q) ≫ Scheme.stalkClosedPointTo a = 𝟙 _ := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, ha]
    simp
  exact congrArg CommRingCat.Hom.hom h

/-- The ground field is exactly the residue field of the point of an actual section over that field. -/
theorem groundRationalPoint_residue_bijective (q : X ⟶ Spec (CommRingCat.of K))
    (a : Spec (CommRingCat.of K) ⟶ X) (ha : a ≫ q = 𝟙 _) :
    let x := a (closedPoint K)
    Function.Bijective ((residue (X.presheaf.stalk x)).comp (groundStalkScalar q x)) := by
  intro x
  let l := (Scheme.stalkClosedPointTo a).hom
  have hl (c : K) : l (groundStalkScalar q x c) = c := RingHom.congr_fun (rationalPoint_stalkRetract q a ha) c
  have hs : Function.Surjective l := fun c => ⟨groundStalkScalar q x c, hl c⟩
  let : IsLocalHom l := .of_surjective _ hs
  have hk : RingHom.ker l = maximalIdeal (X.presheaf.stalk x) := by
    rw [RingHom.ker_eq_comap_bot, ← IsLocalRing.maximalIdeal_comap l, maximalIdeal_eq_bot]
  refine ⟨RingHom.injective _, ?_⟩
  intro r
  obtain ⟨b, rfl⟩ := residue_surjective r
  refine ⟨l b, Ideal.Quotient.eq.mpr ?_⟩
  rw [← hk]
  change l (groundStalkScalar q x (l b) - b) = 0
  rw [map_sub, hl, sub_self]

/-- A morphism out of a rational point induces a surjective residue map at the corresponding actual points. -/
theorem rationalPoint_residueMap_surjective (f : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of K))
    (a : Spec (CommRingCat.of K) ⟶ X) (ha : a ≫ (f ≫ q) = 𝟙 _) :
    Function.Surjective (ResidueField.map (f.stalkMap (a (closedPoint K))).hom) := by
  let x := a (closedPoint K)
  intro r
  obtain ⟨c, hc⟩ := (groundRationalPoint_residue_bijective (f ≫ q) a ha).2 r
  refine ⟨residue (Y.presheaf.stalk (f x)) (groundStalkScalar q (f x) c), ?_⟩
  rw [ResidueField.map_residue]
  change residue (X.presheaf.stalk x)
    (((f.stalkMap x).hom.comp (groundStalkScalar q (f x))) c) = r
  rw [groundStalkScalar_natural]
  exact hc

end WP.AlgebraicGeometry
