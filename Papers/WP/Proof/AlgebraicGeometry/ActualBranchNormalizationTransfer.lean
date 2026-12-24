import Papers.WP.Proof.AlgebraicGeometry.ActualBranchFiniteOverLine

/-! Finite normalization is preserved under finite dominant and localization maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped nonZeroDivisors

variable {A B F L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field F] [Field L]

theorem FiniteNormalization.finite [IsDomain A] [IsDomain B] [Module.Finite A B]
    (h : FiniteNormalization A) (hi : Function.Injective (algebraMap A B)) :
    FiniteNormalization B := by
  intro F L _ _ _ _ _ _ _ _
  let : Algebra A F := ((algebraMap B F).comp (algebraMap A B)).toAlgebra
  let : Algebra A L := ((algebraMap B L).comp (algebraMap A B)).toAlgebra
  let : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply A B F, IsScalarTower.algebraMap_apply A B L,
      IsScalarTower.algebraMap_apply B F L])
  let E := FractionRing A
  have hin : Function.Injective (algebraMap A F) := (IsFractionRing.injective B F).comp hi
  let : Algebra E F := (IsFractionRing.lift (K := E) hin).toAlgebra
  let : IsScalarTower A E F := IsScalarTower.of_algebraMap_eq
    (fun x => (IsFractionRing.lift_algebraMap hin x).symm)
  let : Algebra E L := ((algebraMap F L).comp (algebraMap E F)).toAlgebra
  let : IsScalarTower E F L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A E L := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply A F L, IsScalarTower.algebraMap_apply A E F,
      IsScalarTower.algebraMap_apply E F L])
  let : FiniteDimensional E F := fraction_finite (B := B) hin
  let : FiniteDimensional E L := FiniteDimensional.trans E F L
  let : Module.Finite A (integralClosure A L) := h E L
  exact finite_transfer (A := A)

theorem FiniteNormalization.localization [IsDomain A] (h : FiniteNormalization A)
    (M : Submonoid A) (hm : M ≤ A⁰) (B : Type) [CommRing B] [Algebra A B]
    [IsLocalization M B] : FiniteNormalization B := by
  intro F L _ _ _ _ _ _ _ _
  let : Algebra A F := ((algebraMap B F).comp (algebraMap A B)).toAlgebra
  let : Algebra A L := ((algebraMap B L).comp (algebraMap A B)).toAlgebra
  let : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply A B F, IsScalarTower.algebraMap_apply A B L,
      IsScalarTower.algebraMap_apply B F L])
  obtain ⟨a, ht, hf⟩ := localization_fraction M hm B (FractionRing A)
  let : IsFractionRing A F := IsFractionRing.of_algHom
    (IsFractionRing.liftAlgHom (K := F) (g := IsScalarTower.toAlgHom A B (FractionRing A))
      (IsFractionRing.injective B _))
  have hs : (integralClosure A L).toSubmodule.FG := Module.Finite.iff_fg.mp (h F L)
  obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp hs
  change Module.Finite B (integralClosure B L).toSubmodule
  apply Module.Finite.iff_fg.mpr
  refine Submodule.fg_def.mpr ⟨s, hs, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · intro x hx
    have hx' : x ∈ (integralClosure A L).toSubmodule := he ▸ Submodule.subset_span hx
    exact (show _root_.IsIntegral A x from hx').tower_top
  intro x hx
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x
    (show _root_.IsIntegral B x from hx)
  have hx' : m.val • x ∈ Submodule.span B s :=
    Submodule.span_subset_span A B s (show m.val • x ∈ Submodule.span A s from he.symm ▸ hm)
  obtain ⟨c, hc⟩ := (IsLocalization.map_units B m).exists_left_inv
  have hh := (Submodule.span B s).smul_mem c hx'
  rwa [← IsScalarTower.algebraMap_smul B m.val, smul_smul, hc, one_smul] at hh

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
