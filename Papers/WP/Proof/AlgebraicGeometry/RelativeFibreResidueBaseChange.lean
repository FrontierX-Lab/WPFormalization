import Mathlib.AlgebraicGeometry.Fiber
import Papers.WP.Proof.AlgebraicGeometry.RelativeResidueFieldPointIdentification

/-! Comparison of the actual original field pullback and the scheme fibre at a lifted residue point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace WP.AlgebraicGeometry

/-- The residue field pullback of the old fibre is the actual fibre after base change at a lifted residue point, with both original projections. -/
theorem relativeFibreResidueBaseChange {X S S' : Scheme.{u}} (f : X ⟶ S) (s : S)
    (j : S' ⟶ S) {L : Type u} [Field L] (a : Spec (CommRingCat.of L) ⟶ Spec (S.residueField s))
    (r : Spec (CommRingCat.of L) ⟶ S') [SurjectiveOnStalks r]
    (hr : r ≫ j = a ≫ S.fromSpecResidueField s) :
    let q := f.fiberToSpecResidueField s
    let p := pullback.snd q a
    let _X' := pullback f j
    let f' := pullback.snd f j
    let s' := r (closedPoint L)
    let k := Spec.map (residueFieldPointEquiv r).toCommRingCatIso.hom
    ∃ e : pullback q a ≅ f'.fiber s',
      e.hom ≫ f'.fiberToSpecResidueField s' = p ≫ k ∧
      e.hom ≫ f'.fiberι s' ≫ pullback.fst f j = pullback.fst q a ≫ f.fiberι s := by
  intro q p X' f' s' k
  let t := pullback.fst q a ≫ f.fiberι s
  have hOuter : IsPullback t p f (r ≫ j) := by
    rw [hr]
    exact (IsPullback.of_hasPullback q a).paste_horiz (IsPullback.of_hasPullback f (S.fromSpecResidueField s))
  let z : pullback q a ⟶ X' := pullback.lift t (p ≫ r) (by rw [Category.assoc]; exact hOuter.w)
  have hz₁ : z ≫ pullback.fst f j = t := pullback.lift_fst _ _ _
  have hz₂ : z ≫ f' = p ≫ r := pullback.lift_snd _ _ _
  have hOuter' : IsPullback (z ≫ pullback.fst f j) p f (r ≫ j) := hz₁.symm ▸ hOuter
  have hTop : IsPullback z p f' r := hOuter'.of_right hz₂ (IsPullback.of_hasPullback f j)
  have hk : k ≫ S'.fromSpecResidueField s' = r := residueFieldPointEquiv_comp r
  let : IsIso k := inferInstanceAs (IsIso (Spec.map (residueFieldPointEquiv r).toCommRingCatIso.hom))
  have hBottom : IsPullback r k (𝟙 S') (S'.fromSpecResidueField s') :=
    (IsPullback.of_horiz_isIso_mono (fst := k) (g := 𝟙 S') ⟨by rw [Category.comp_id, hk]⟩).flip
  have hFibre : IsPullback z (p ≫ k) f' (S'.fromSpecResidueField s') := by
    simpa only [Category.comp_id] using hTop.paste_vert hBottom
  refine ⟨hFibre.isoPullback, hFibre.isoPullback_hom_snd, ?_⟩
  have hleft : hFibre.isoPullback.hom ≫ f'.fiberι s' = z := hFibre.isoPullback_hom_fst
  rw [← Category.assoc, hleft, hz₁]

end WP.AlgebraicGeometry
