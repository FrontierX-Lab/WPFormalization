import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSocleContraction

/-! Fibrewise descent of intrinsic infinitesimal points along a Cartesian
contraction fibre. The result is natural on local reduced test rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A natural first-order displacement on local reduced test points, over
the fixed base of a morphism. -/
structure ActualLocalPointDisplacement {X Z : Scheme.{0}} (p : X ⟶ Z) where
  lift {C : Type} [CommRing C] [_root_.IsReduced C] [IsLocalRing C]
    (w : Spec (CommRingCat.of C) ⟶ X) : Spec (CommRingCat.of C[ε]) ⟶ X
  reduction {C : Type} [CommRing C] [_root_.IsReduced C] [IsLocalRing C]
    (w : Spec (CommRingCat.of C) ⟶ X) :
    actualSocleArrow (fstHom C C C).toRingHom ≫ lift w = w
  over_base {C : Type} [CommRing C] [_root_.IsReduced C] [IsLocalRing C]
    (w : Spec (CommRingCat.of C) ⟶ X) :
    lift w ≫ p = Spec.algebraMap C C[ε] ≫ w ≫ p
  natural {C D : Type} [CommRing C] [_root_.IsReduced C] [IsLocalRing C]
    [CommRing D] [_root_.IsReduced D] [IsLocalRing D]
    (w : Spec (CommRingCat.of C) ⟶ X) (v : C →+* D) :
    actualSocleArrow (actualSocleDualMap v) ≫ lift w = lift (actualSocleArrow v ≫ w)

private abbrev red {B : Type} [CommRing B] (x : B) :=
  actualSocleArrow (Ideal.Quotient.mk (Ideal.span {x}))

variable {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B]
    (x : B) (hx : x ≠ 0) (hm : x ∈ IsLocalRing.maximalIdeal B)
    (hk : ∀ r ∈ IsLocalRing.maximalIdeal B, r * x = 0)
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of B)) g n)
    (a : F ⟶ F) (hr : (cartesianStableFamilyFunctor (red x)).map a = 𝟙 _)
    {X Y Z : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of B))
    (c : F.prestable.curve ⟶ Y) (hc : c ≫ p = F.prestable.projection)
    (ha : a.iso.hom ≫ c = c)
    (j : X ⟶ F.prestable.curve) (π : X ⟶ Z) (m : Z ⟶ Y)
    (P : IsPullback j π c m)

include hr hc ha P in
/-- Intrinsic points induce a natural displacement of the entire contraction
fibre, with its composite to the total curve given by the prescribed lift. -/
theorem actualStableMarked_socle_pullback :
    ∃ d : ActualLocalPointDisplacement π,
      ∀ {C : Type} [CommRing C] [_root_.IsReduced C] [IsLocalRing C]
        (w : Spec (CommRingCat.of C) ⟶ X),
        ActualStableMarkedSoclePoint x hx hm hk F a (w ≫ j) (d.lift w ≫ j) := by
  have ex {C : Type} [CommRing C] [_root_.IsReduced C] [IsLocalRing C]
      (w : Spec (CommRingCat.of C) ⟶ X) :
      ∃ q : Spec (CommRingCat.of C[ε]) ⟶ X,
        ActualStableMarkedSoclePoint x hx hm hk F a (w ≫ j) (q ≫ j) ∧
        q ≫ π = Spec.algebraMap C C[ε] ≫ w ≫ π := by
    obtain ⟨z, hz, _⟩ := actualStableMarked_socle_point_existsUnique x hx hm hk F a hr (w ≫ j)
    have he : z ≫ c = (Spec.algebraMap C C[ε] ≫ w ≫ π) ≫ m := by
      rw [hz.contracted x hx hm hk F a hr p c hc ha, Category.assoc, P.w,
        Category.assoc, Category.assoc]
    refine ⟨P.lift z _ he, ?_, P.lift_snd _ _ _⟩
    rw [P.lift_fst]
    exact hz
  choose q hq using @ex
  refine ⟨⟨fun w => q w, ?_, fun w => (hq w).2, ?_⟩,
    fun w => (hq w).1⟩
  · intro C _ _ _ w
    apply P.hom_ext
    · rw [Category.assoc]
      exact (hq w).1.reduction x hx hm hk F a
    · rw [Category.assoc, (hq w).2, ← Category.assoc]
      have e : actualSocleArrow (fstHom C C C).toRingHom ≫ Spec.algebraMap C C[ε] = 𝟙 _ := by
        unfold actualSocleArrow Spec.algebraMap
        rw [← Spec.map_comp]
        exact Spec.map_id _
      rw [e, Category.id_comp]
  · intro C D _ _ _ _ _ _ w v
    apply P.hom_ext
    · rw [Category.assoc]
      have h := (hq w).1.comp x hx hm hk F a v
      rw [← Category.assoc] at h
      exact (actualStableMarked_socle_point_existsUnique x hx hm hk F a hr
        ((actualSocleArrow v ≫ w) ≫ j)).unique h (hq _).1
    · have e : actualSocleArrow (actualSocleDualMap v) ≫ Spec.algebraMap C C[ε] =
          Spec.algebraMap D D[ε] ≫ actualSocleArrow v := by
        unfold actualSocleArrow Spec.algebraMap
        rw [← Spec.map_comp, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ =>
          TrivSqZeroExt.ext rfl (map_zero v)))
      rw [Category.assoc, (hq w).2, (hq (actualSocleArrow v ≫ w)).2,
        ← Category.assoc, e, Category.assoc, Category.assoc]

/-- A displaced point on a Cartesian fibre is constant precisely when its
projection back to the original curve is constant. -/
theorem actualLocalPointDisplacement_constant_iff {T : Scheme.{0}} {j : X ⟶ T}
    {π : X ⟶ Z} {c : T ⟶ Y} {m : Z ⟶ Y} (P : IsPullback j π c m)
    (d : ActualLocalPointDisplacement π) {C : Type} [CommRing C] [_root_.IsReduced C]
    [IsLocalRing C] (w : Spec (CommRingCat.of C) ⟶ X) :
    d.lift w = Spec.algebraMap C C[ε] ≫ w ↔
      d.lift w ≫ j = Spec.algebraMap C C[ε] ≫ w ≫ j := by
  constructor
  · intro h
    rw [h, Category.assoc]
  · intro h
    apply P.hom_ext
    · rw [h, Category.assoc]
    · rw [d.over_base, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
