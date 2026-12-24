import Papers.WP.Proof.AlgebraicGeometry.ActualNodalAtClosedPoints

/-! Rational lifts in a closed affine pullback of the finite source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open BranchTrace NodeLaurent Polynomial WP.Geometry.NodeAlgebra

variable {k B C : Type} [Field k] [IsAlgClosed k] [CommRing B] [CommRing C]
  [Algebra k C] {N S : Scheme.{0}}

theorem closed_evaluation (c : pt C) [LocallyOfFiniteType (Spec.algebraMap k C)]
    (hc : IsClosed ({c} : Set (pt C))) : ∃ v : C →ₐ[k] k, rational v = c := by
  let f := Spec.algebraMap k C
  let a := pointOfClosedPoint f c hc
  let v := Spec.preimage a
  have he : CommRingCat.ofHom (algebraMap k C) ≫ v = 𝟙 _ := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp,show Spec.map v = a from Spec.map_preimage a,Spec.map_id]
    exact pointOfClosedPoint_comp f c hc
  let w : C →ₐ[k] k := {
    __ := v.hom
    commutes' := fun x => ConcreteCategory.congr_hom he x }
  refine ⟨w,?_⟩
  change Spec.map v (closedPoint k) = c
  rw [show Spec.map v = a from Spec.map_preimage a]
  exact pointOfClosedPoint_apply _ _ _ _

omit [IsAlgClosed k] in
theorem evaluation_rational (v : C →ₐ[k] k) : evaluationPoint v = rational v := by
  apply PrimeSpectrum.ext
  change RingHom.ker v.toRingHom = (maximalIdeal k).comap v.toRingHom
  rw [maximalIdeal_eq_bot,RingHom.ker_eq_comap_bot]

theorem source_fibre (q : N ⟶ S) [LocallyOfFiniteType q] [GeometricallyReduced q]
    (b : pt k ⟶ S) (w : pt B ⟶ N) [IsOpenImmersion w] (c : pt C ⟶ pt B)
    (H : IsPullback c (Spec.algebraMap k C) (w ≫ q) b)
    (y : ↥(pullback q b)) (hy : IsClosed ({y} : Set ↥(pullback q b)))
    (t : pt B) (ht : w t = pullback.fst q b y) :
    _root_.IsReduced C ∧
    ∃ (a : pt C ⟶ pullback q b) (v : C →ₐ[k] k), IsOpenImmersion a ∧
      a ≫ pullback.fst q b = c ≫ w ∧ a (rational v) = y ∧ c (rational v) = t ∧
      (Good (Spec.algebraMap k C) (rational v) → Good (pullback.snd q b) y) := by
  let p := Spec.algebraMap k C
  let a := pullback.lift (c ≫ w) p
    ((Category.assoc _ _ _).trans H.w : (c ≫ w) ≫ q = p ≫ b)
  have ha : a ≫ pullback.fst _ _ = c ≫ w := pullback.lift_fst _ _ _
  have he : a ≫ pullback.snd _ _ = p := pullback.lift_snd _ _ _
  have hp : IsPullback c a w (pullback.fst q b) := by
    refine IsPullback.of_bot ?_ ha.symm (.of_hasPullback _ _)
    rw [he]
    exact H
  let : IsOpenImmersion a := MorphismProperty.of_isPullback hp inferInstance
  let : IsReduced (pullback q b) :=
    GeometricallyReduced.geometrically_isReduced b _ _ (IsPullback.of_hasPullback q b)
  have hC : _root_.IsReduced C :=
    (affine_isReduced_iff (CommRingCat.of C)).mp (isReduced_of_isOpenImmersion a)
  obtain ⟨x,hx,hx'⟩ := Scheme.exists_preimage_of_isPullback hp t y ht
  have hxC : IsClosed ({x} : Set (pt C)) := by
    have h := hy.preimage a.continuous
    have e : a ⁻¹' ({y} : Set ↥(pullback q b)) = {x} := by
      ext z
      change a z = y ↔ z = x
      rw [← hx',a.isOpenEmbedding.injective.eq_iff]
    exact e ▸ h
  let : LocallyOfFiniteType p := by rw [← he]; infer_instance
  obtain ⟨v,hv⟩ := closed_evaluation (k := k) x hxC
  refine ⟨hC,a,v,inferInstance,ha,hv ▸ hx',hv ▸ hx,?_⟩
  intro h
  rw [← hx',← hv]
  apply actualNodalPoint_of_etaleLift _ a (rational v)
  rw [he]
  exact h
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
