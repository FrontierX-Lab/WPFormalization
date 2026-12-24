import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameIsomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinSocleInduction

/-! Lifting an entire prescribed framed pencil from the closed field fibre of a
flat separated curve over an arbitrary local Artin ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {K ι : Type} [Field K] {Z : Scheme.{0}} {r : Z ⟶ Spec (CommRingCat.of K)}
    {P : Coordinates Z} {d : ι → ℕ} {o : ι}

private def Liftable (B : AffineFrame r P d o) (A : Type) [CommRing A] (ρ : A →+* K) : Prop :=
  ∀ (X : Scheme.{0}) (q : X ⟶ Spec (CommRingCat.of A))
    [Flat q] [LocallyOfFiniteType q] [IsSeparated q] (i : Z ⟶ X),
    IsPullback i r q (Spec.map (CommRingCat.ofHom ρ)) →
      ∃ (T : Coordinates X) (E : AffineFrame q T d o), Reduces i B E ∧ Difference T.g T.V 1

private theorem step (B : AffineFrame r P d o) (hd : d o = 0) (h₀ : ∀ j, d j = 0 → j = o)
    (A : Type) [CommRing A] [IsLocalRing A] (ρ : A →+* K)
    (e : A) (he : e ≠ 0) (hm : e ∈ IsLocalRing.maximalIdeal A)
    (hk : ∀ b ∈ IsLocalRing.maximalIdeal A, b * e = 0)
    (u : (A ⧸ Ideal.span {e}) →+* K) (hu : u.comp (Ideal.Quotient.mk (Ideal.span {e})) = ρ)
    (ih : Liftable B _ u) : Liftable B A ρ := by
  intro X q _ _ _ i h
  let y := Spec.map (CommRingCat.ofHom u)
  have hy : y ≫ cut e = Spec.map (CommRingCat.ofHom ρ) := by
    rw [← hu]
    exact (Spec.map_comp (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {e})))
      (CommRingCat.ofHom u)).symm
  let j := pullback.lift i (r ≫ y) (show i ≫ q = (r ≫ y) ≫ cut e by
    rw [Category.assoc, hy, h.w])
  have hj : j ≫ pullback.fst q (cut e) = i := pullback.lift_fst _ _ _
  have hv : j ≫ pullback.snd q (cut e) = r ≫ y := pullback.lift_snd _ _ _
  have hi : IsPullback j r (pullback.snd q (cut e)) y := by
    apply IsPullback.of_right _ hv (IsPullback.of_hasPullback q (cut e))
    rw [hj, hy]
    exact h
  obtain ⟨T, E, hE, hD⟩ := ih _ _ j hi
  obtain ⟨S, F, hF, hS⟩ := lift_step he (hk e hm) hk (IsPullback.of_hasPullback q (cut e))
    hd h₀ E hD
  exact ⟨S, F, hj ▸ hE.comp hF, hS⟩

/-- The given pencil, including both affine bases, lifts over the full Artin
ring. It agrees with the input on the specified closed fibre. -/
theorem lift_artin {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (ρ : A →+* K) (hρ : Function.Surjective ρ)
    {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of A)}
    [Flat q] [LocallyOfFiniteType q] [IsSeparated q] {i : Z ⟶ X}
    (h : IsPullback i r q (Spec.map (CommRingCat.ofHom ρ)))
    (hd : d o = 0) (h₀ : ∀ j, d j = 0 → j = o)
    (B : AffineFrame r P d o) (hD : Difference P.g P.V 1) :
    ∃ (T : Coordinates X) (E : AffineFrame q T d o), Reduces i B E ∧ Difference T.g T.V 1 := by
  have hL := actualLocalArtinSocleInduction (Liftable B) (by
    intro D _ u hu Y p _ _ _ j hj
    let _ : IsIso (CommRingCat.ofHom u) := (ConcreteCategory.isIso_iff_bijective _).mpr hu
    exact lift_iso hj B hD) (fun D _ _ _ => step B hd h₀ D) ρ hρ
  exact hL X q i h

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
