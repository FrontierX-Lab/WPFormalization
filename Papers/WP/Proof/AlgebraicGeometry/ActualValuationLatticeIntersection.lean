import Papers.WP.Proof.AlgebraicGeometry.ActualValuationSaturatedKernel

/-! Intersections of embedded generic modules with finite lattices of coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] {A M N B : Type}
    [CommRing A] [Algebra V A] [Module.IsTorsionFree V A] [Algebra.FiniteType V A]
    [AddCommGroup M] [Module A M] [Module V M] [IsScalarTower V A M]
    [Module.Finite A M] [Module.IsTorsionFree V M]

include V in
theorem saturated_fg (P : Submodule A M)
    (hs : ∀ (a : V), a ≠ 0 → ∀ x : M, a • x ∈ P → x ∈ P) : P.FG := by
  let : Module.IsTorsionFree V (M ⧸ P) := Module.isTorsionFree_iff_smul_eq_zero.mpr (by
    intro a x hx
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    obtain ⟨y, rfl⟩ := P.mkQ_surjective x
    change a • Submodule.Quotient.mk y = (0 : M ⧸ P) at hx
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hs a ha y hx))
  have h := saturated_kernel V P.mkQ
  rwa [Submodule.ker_mkQ] at h

variable [AddCommGroup N] [Module A N] [Module V N] [IsScalarTower V A N]
    [Module.IsTorsionFree V N] [AddCommGroup B] [Module A B] [Module V B]
    [IsScalarTower V A B]

theorem lattice_intersection (ι : M →ₗ[A] N) (f : B →ₗ[A] N) (hf : Function.Injective f)
    (hd : ∀ (a : V), a ≠ 0 → Function.Surjective (fun x : B => a • x))
    (P : Submodule A B) (hp : ∀ x, x ∈ P ↔ f x ∈ LinearMap.range ι) : P.FG := by
  let Q := (LinearMap.range f).comap ι
  have hq : Q.FG := by
    apply saturated_fg V
    rintro a ha x ⟨b, hb⟩
    obtain ⟨y, rfl⟩ := hd a ha b
    refine ⟨y, smul_right_injective N ha ?_⟩
    exact ((f.restrictScalars V).map_smul a y).symm.trans
      (hb.trans ((ι.restrictScalars V).map_smul a x))
  have he : P.map f = Q.map ι := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨y, hy⟩ := (hp b).mp hb
      exact ⟨y, ⟨b, hy.symm⟩, hy⟩
    · rintro ⟨y, ⟨b, hb⟩, rfl⟩
      exact ⟨b, (hp _).mpr ⟨y, hb.symm⟩, hb⟩
  have hmap := hq.map ι
  rw [← he] at hmap
  exact Submodule.fg_of_fg_map_injective f hf hmap

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
