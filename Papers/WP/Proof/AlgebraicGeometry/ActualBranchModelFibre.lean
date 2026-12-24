import Papers.WP.Proof.AlgebraicGeometry.ActualBranchFibreFinite

/-! The covers of all field fibres of the stable target are finite and proper. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X Y D N : Scheme.{0}}

local notation "V" => Spec (CommRingCat.of R)
local notation "η" => Spec.algebraMap R K


variable [Algebra ℂ R] [IsIntegral D] [IsIntegral Y]
    {u : Y ⟶ D} {q : Y ⟶ Spec (CommRingCat.of K)} {p : D ⟶ Spec (CommRingCat.of R)} [Flat p]

theorem finite_lifts (h : IsPullback u q p (η)) (hc : SepTree.Charts p)
    (f : X ⟶ Y) [IsFinite f] [Flat f] (i : X ⟶ N) [QuasiCompact i]
    (j : N ⟶ D) [IsIntegralHom j] (he : i ≫ j = f ≫ u) (hi : i.ker = ⊥) :
    FiniteGeometricLifts j := by
  intro L _ _ y
  let ρ := Spec.preimage (y ≫ p ≫ Spec.algebraMap ℂ R)
  let _ := ρ.hom.toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (R := ℂ) ρ.hom.injective
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : D.Opens)) (x := y (IsLocalRing.closedPoint L)) (by simp)
  have : Nonempty U := ⟨_, hx⟩
  have : IsIntegrallyClosed Γ(D, U) := target_normal hc _ hU
  obtain ⟨d, hd⟩ := uniform_chart_degree h f i j he hi U hU
  have hy : Set.range y ⊆ U := by
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z (IsLocalRing.closedPoint L)]
  let I := {s : Spec (CommRingCat.of L) ⟶ N | s ≫ j = y}
  exact (count_lifts j U hU d hd y hy (fun s : I => s.val)
    (fun s => s.property) Subtype.val_injective).1

theorem finite_model_fibre [IsProper p] (h : IsPullback u q p (η)) (hc : SepTree.Charts p)
    (f : X ⟶ Y) [IsFinite f] [Flat f] (i : X ⟶ N) [QuasiCompact i]
    (j : N ⟶ D) [IsIntegralHom j] (he : i ≫ j = f ≫ u) (hi : i.ker = ⊥)
    [GeometricallyReduced (j ≫ p)] {L : Type} [Field L] (y : Spec (CommRingCat.of L) ⟶ V) :
    IsFinite (induced j p y) ∧ IsProper (pullback.snd (j ≫ p) y) := by
  have : IsAffineHom u := MorphismProperty.of_isPullback h.flip
    (show IsAffineHom (η) by infer_instance)
  have : Flat u := MorphismProperty.of_isPullback h.flip fraction_flat
  have : Flat (i ≫ j) := by rw [he]; infer_instance
  have : IsAffineHom (i ≫ j) := by rw [he]; infer_instance
  have hg := cover_generalizing i j hi (fun U hU _ => target_normal hc U hU)
  have hf := finite_lifts h hc f i j he hi
  have hn := fibre_finite j p (Spec.algebraMap ℂ R) hg hf y
  have hs : induced j p y ≫ pullback.snd p y = pullback.snd (j ≫ p) y :=
    pullback.lift_snd _ _ _
  exact ⟨hn, by rw [← hs]; infer_instance⟩


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
