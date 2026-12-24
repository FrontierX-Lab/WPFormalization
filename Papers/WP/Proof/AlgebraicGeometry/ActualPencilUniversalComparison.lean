import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilParameterPullback

/-! A framed pencil over any affine complex scheme is the actual pullback
of the universal pencil along the point read from its multiplication table. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X : Scheme.{0}} {A : Type} [CommRing A] [Algebra ℂ A] {m g : ℕ}
    {q : X ⟶ Spec (CommRingCat.of A)} {P : Coordinates X}

theorem AffineFrame.universal_pullback (B : AffineFrame q P (weight m g) none)
    (a : param m g →ₐ[ℂ] A) (h : B.point rfl = a) :
    ∃ v : X ⟶ curve (universalParameter m g),
      IsPullback v q (PencilGrad.family m g) (Spec.map (CommRingCat.ofHom a.toRingHom)) ∧
      Reduces v B (standardAffineFrame (universalParameter m g)) := by
  let t := Spec.map (CommRingCat.ofHom a.toRingHom)
  let E := standardAffineFrame (universalParameter m g)
  let H := IsPullback.of_hasPullback (ground (universalParameter m g)) t
  let T := E.baseChange H
  have ht : T.point rfl = a := by
    have hw := (E.reduces_baseChange H).point a H.w rfl
    rw [← hw, show E = standardAffineFrame (universalParameter m g) from rfl, standard_point]
    rfl
  have he : T.table = B.table := by
    funext z
    rw [← T.point_apply rfl, ← B.point_apply rfl, ht, h]
  obtain ⟨e, ⟨hq, hE⟩, _⟩ := B.iso_of_table T he
  refine ⟨e.hom ≫ pullback.fst _ t, ?_, hE.comp (E.reduces_baseChange H)⟩
  refine H.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) ?_ (by simp [PencilGrad.family]) (by simp [t])
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← hq, Iso.inv_hom_id_assoc]

theorem standard_reduces (a : param m g →ₐ[ℂ] A) :
    ∃ v : curve a ⟶ curve (universalParameter m g),
      IsPullback v (ground a) (family m g) (Spec.map (CommRingCat.ofHom a.toRingHom)) ∧
      Reduces v (standardAffineFrame a) (standardAffineFrame (universalParameter m g)) :=
  (standardAffineFrame a).universal_pullback a (standard_point a)

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
