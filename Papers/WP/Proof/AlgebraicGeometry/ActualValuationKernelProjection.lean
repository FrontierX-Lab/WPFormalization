import Papers.WP.Proof.AlgebraicGeometry.ActualBranchFiniteGaussCentre

/-! Projecting onto the saturated relations of a finite lattice over a valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]

theorem finite_free_of_torsion_free (V M : Type) [CommRing V] [IsDomain V] [ValuationRing V]
    [AddCommGroup M] [Module V M] [Module.IsTorsionFree V M] [Module.Finite V M] :
    Module.Free V M := by
  let : Module.Flat V M := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
    apply bot_unique
    intro x hx
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
    exact (smul_eq_zero.mp ha).resolve_left (nonZeroDivisors.ne_zero a.property)
  exact Module.free_of_flat_of_isLocalRing

theorem kernel_projection {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module V M] [Module V N] [Module.IsTorsionFree V N]
    (f : M →ₗ[V] N) {H : Submodule V M} (hH : H.FG)
    (π : M →ₗ[V] M) (hπ : ∀ x, π x ∈ H) :
    ∃ p : M →ₗ[V] M, (∀ x, p x ∈ H) ∧ (∀ x, f (p x) = 0) ∧
      (∀ x, f (π x) = 0 → p x = π x) := by
  let u := f.domRestrict H
  let : Module.Finite V H := Module.Finite.iff_fg.mpr hH
  let : Module.Finite V (LinearMap.range u) :=
    Module.Finite.of_surjective u.rangeRestrict
      (LinearMap.range_eq_top.mp u.range_rangeRestrict)
  let : Module.Free V (LinearMap.range u) := finite_free_of_torsion_free V _
  obtain ⟨s, hs⟩ := u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict
  let p := π - H.subtype.comp (s.comp (u.rangeRestrict.comp (π.codRestrict H hπ)))
  refine ⟨p, fun x => H.sub_mem (hπ x) (s _).property, ?_, ?_⟩
  · intro x
    have he := LinearMap.congr_fun hs (u.rangeRestrict ⟨π x, hπ x⟩)
    change f (π x - (s (u.rangeRestrict ⟨π x, hπ x⟩)).val) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val he).symm
  · intro x hx
    have he : u.rangeRestrict ⟨π x, hπ x⟩ = 0 := Subtype.ext hx
    change π x - (s (u.rangeRestrict ⟨π x, hπ x⟩)).val = π x
    rw [he, map_zero, Submodule.coe_zero, sub_zero]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
