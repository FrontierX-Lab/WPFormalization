import Papers.WP.Proof.AlgebraicGeometry.ActualBranchPolynomialNormalization

/-! Pass finite normalization on the affine line to finite dominant charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


def FiniteNormalization (A : Type) [CommRing A] : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [Algebra A F] [IsFractionRing A F] [Algebra A L]
    [Algebra F L] [IsScalarTower A F L] [FiniteDimensional F L],
    Module.Finite A (integralClosure A L)

theorem line_normalization (V K : Type) [CommRing V] [IsDomain V] [ValuationRing V]
    [Algebra ℂ V] [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K] :
    FiniteNormalization (Polynomial V) :=
  fun F L _ _ _ _ _ _ _ _ => polynomial_normalization (K := K) F L

variable {A B F L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field F] [Field L]

theorem fraction_finite [IsDomain A] [IsDomain B] [Module.Finite A B]
    [Algebra A F] [Algebra A L] [Algebra B L] [Algebra F L] [IsFractionRing B L]
    [IsScalarTower A B L] [IsScalarTower A F L] (hi : Function.Injective (algebraMap A L)) :
    FiniteDimensional F L := by
  obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp
    (Module.Finite.fg_top (R := A) (M := B))
  have h : (Ideal.span ({1} : Set B) : Set B) ⊆ Submodule.span A s := by
    rw [he]
    exact Set.subset_univ _
  have h' := IsFractionRing.ideal_span_singleton_map_subset A (K := F) hi h
  rw [map_one, Ideal.span_singleton_one] at h'
  exact Module.Finite.of_fg_top
    (Submodule.fg_def.mpr ⟨_, hs.image (algebraMap B L), top_unique h'⟩)

theorem finite_transfer [Module.Finite A B] [Algebra A L] [Algebra B L]
    [IsScalarTower A B L] [Module.Finite A (integralClosure A L)] :
    Module.Finite B (integralClosure B L) := by
  have he : (integralClosure B L).toSubmodule.restrictScalars A =
      (integralClosure A L).toSubmodule := by
    ext x
    exact ⟨fun h => isIntegral_trans (A := B) x h, fun h => IsIntegral.tower_top (R := A) h⟩
  have hg : (integralClosure B L).toSubmodule.FG := by
    apply Module.Finite.iff_fg.mp
    let : Module.Finite A (integralClosure B L).toSubmodule := by
      change Module.Finite A ((integralClosure B L).toSubmodule.restrictScalars A)
      rw [he]
      exact inferInstanceAs (Module.Finite A (integralClosure A L))
    exact Module.Finite.of_restrictScalars_finite A _ _
  exact Module.Finite.iff_fg.mpr hg

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
