import Papers.WP.Proof.AlgebraicGeometry.ActualBranchRelativeSquare

/-! The branched cover over the marked rational tree is finite on the entire model. -/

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
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap R K


variable [Algebra ℂ R] [IsAlgClosed K]

set_option maxHeartbeats 2200000 in
-- Transport the chart square through the affine presentation of the relative normalization.
theorem finite_actual [IsIntegral Y] [IsReduced X]
    {u : Y ⟶ D} [IsAffineHom u] {q : Y ⟶ k} {p : D ⟶ V}
    [Flat p] [LocallyOfFiniteType p] [LocallyOfFiniteType q] (h : IsPullback u q p (η))
    (hc : SepTree.Charts p) (f : X ⟶ Y) [IsFinite f] [Flat f] :
    IsFinite (f ≫ u).fromNormalization := by
  apply finite_basis
  intro x
  obtain ⟨U, hx, _, hU, _, hn⟩ := target_normalization_basis K hc x ⊤ trivial
  refine ⟨U, hx, hU, finite_normalization_app _ hU ?_⟩
  have hu := hU.preimage u
  have : Nonempty (u ⁻¹ᵁ U) := by
    obtain ⟨z, hz, hz'⟩ := Flat.generalizingMap p (specializes (K := K) (p x))
    obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback h z _ hz'
    exact ⟨y, show u y ∈ U from hy.symm ▸ hz.mem_open U.isOpen hx⟩
  let _ := (scalars q (u ⁻¹ᵁ U)).hom.toAlgebra
  let : Algebra.FiniteType K Γ(Y, u ⁻¹ᵁ U) :=
    (q.finiteType_appLE (isAffineOpen_top _) hu (by simp)).comp
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv).surjective)
  let : IsNoetherianRing Γ(Y, u ⁻¹ᵁ U) := Algebra.FiniteType.isNoetherianRing K _
  have he : (scalars p U).hom.Flat := RingHom.Flat.comp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv))
    (p.flat_appLE (isAffineOpen_top _) hU (by simp))
  have he' : (scalars p U).hom.FiniteType :=
    (p.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective)
  have hfl := f.flat_appLE hu (hu.preimage f) le_rfl
  rw [f.appLE_eq_app] at hfl
  exact relative_square (scalars p U) (u.app U) (f.app (u ⁻¹ᵁ U)) hn he he'
    (generic_localization _ _ _ (generic_square h U hU)) (f.finite_app _ hu) hfl

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
