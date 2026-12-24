import Papers.WP.Proof.AlgebraicGeometry.ActualBranchDegreeSquare

/-! The same degree bound applies to all points over each original affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {R K : Type} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X Y D N : Scheme.{0}}

local notation "V" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap R K


open scoped nonZeroDivisors

private theorem restrict_injective (i : X ⟶ N) [QuasiCompact i] (hi : i.ker = ⊥)
    (W : N.Opens) (Z : X.Opens) (h : Z = i ⁻¹ᵁ W) : Function.Injective (i.appLE W Z h.le) := by
  have : IsSchemeTheoreticallyDominant i := ⟨hi⟩
  subst Z
  rw [i.appLE_eq_app]
  exact i.app_injective _

private theorem compose_eq {f g : X ⟶ D} (he : f = g) {U : D.Opens} {W : X.Opens}
    {h : W ≤ f ⁻¹ᵁ U} {h' : W ≤ g ⁻¹ᵁ U} : f.appLE U W h = g.appLE U W h' := by
  subst g
  rfl

set_option maxHeartbeats 1100000 in
-- Keep the actual generic fibre rings and the chosen affine chart on the target.
theorem uniform_chart_degree [IsIntegral D] [IsIntegral Y]
    {u : Y ⟶ D} {q : Y ⟶ k} {p : D ⟶ V} [Flat p] (h : IsPullback u q p (η))
    (f : X ⟶ Y) [IsFinite f] [Flat f] (i : X ⟶ N) [QuasiCompact i]
    (j : N ⟶ D) [IsIntegralHom j] (he : i ≫ j = f ≫ u) (hi : i.ker = ⊥)
    (U : D.Opens) (hU : IsAffineOpen U) [Nonempty U] [IsIntegrallyClosed Γ(D, U)] :
    letI := (j.app U).hom.toAlgebra
    ∃ d : ℕ, ∀ x : Γ(N, j ⁻¹ᵁ U), ∃ t : Polynomial Γ(D, U),
      t.Monic ∧ t.natDegree ≤ d ∧ Polynomial.aeval x t = 0 := by
  have : IsAffineHom u := MorphismProperty.of_isPullback h.flip
    (show IsAffineHom (η) by infer_instance)
  have hu := hU.preimage u
  have : Nonempty (u ⁻¹ᵁ U) := by
    obtain ⟨x, hx⟩ := Classical.choice (inferInstance : Nonempty U)
    obtain ⟨z, hz, hz'⟩ := Flat.generalizingMap p (specializes (K := K) (p x))
    obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback h z _ hz'
    exact ⟨y, show u y ∈ U from hy.symm ▸ hz.mem_open U.isOpen hx⟩
  have hin : f ⁻¹ᵁ u ⁻¹ᵁ U = i ⁻¹ᵁ j ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, he]
  have hfl := f.flat_appLE hu (hu.preimage f) le_rfl
  rw [f.appLE_eq_app] at hfl
  refine degree_square (u.app U) (f.app (u ⁻¹ᵁ U)) (j.app U) (i.appLE _ _ hin.le) ?_
    (R⁰.map (scalars p U).hom) (generic_localization _ _ _ (generic_square h U hU))
    (f.finite_app _ hu) hfl (restrict_injective i hi _ _ hin) (j.isIntegral_app _ hU)
  rw [← Scheme.Hom.comp_app, ← Scheme.Hom.comp_appLE, Scheme.Hom.app_eq_appLE]
  exact compose_eq he.symm


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
