import Papers.WP.Proof.AlgebraicGeometry.ActualValuationSquareZeroPresentation

/-! Saturated relations of finite modules over finite type valuation algebras. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open MulOpposite

variable (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] {A M N : Type}
    [CommRing A] [Algebra V A] [Module.IsTorsionFree V A] [Algebra.FiniteType V A]
    [AddCommGroup M] [Module A M] [Module V M] [IsScalarTower V A M]
    [AddCommGroup N] [Module A N] [Module V N] [IsScalarTower V A N]
    [Module.Finite A M] [Module.IsTorsionFree V M] [Module.IsTorsionFree V N]

include V

set_option maxHeartbeats 1100000 in
-- Compare the two square-zero extensions and restrict their kernel to the linear part.
theorem saturated_kernel_surjective (f : M →ₗ[A] N) (hf : Function.Surjective f) :
    (LinearMap.ker f).FG := by
  let : Module.Finite A N := Module.Finite.of_surjective f hf
  let : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  let : Module Aᵐᵒᵖ N := Module.compHom N (RingEquiv.toOpposite A).symm.toRingHom
  let : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  let : IsCentralScalar A N := ⟨fun _ _ => rfl⟩
  let : IsScalarTower V Aᵐᵒᵖ M := ⟨fun v a m => smul_assoc v (unop a) m⟩
  let : IsScalarTower V Aᵐᵒᵖ N := ⟨fun v a m => smul_assoc v (unop a) m⟩
  let : IsScalarTower V A (TrivSqZeroExt A M) := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower V A (TrivSqZeroExt A N) := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.FinitePresentation V (TrivSqZeroExt A M) := square_presentation V A M
  let : Algebra.FinitePresentation V (TrivSqZeroExt A N) := square_presentation V A N
  let g := (TrivSqZeroExt.map f).restrictScalars V
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hf y.snd
    refine ⟨(y.fst, x), TrivSqZeroExt.ext ?_ ?_⟩
    · exact TrivSqZeroExt.fst_map f _
    · exact (TrivSqZeroExt.snd_map f (y.fst, x)).trans hx
  let J := RingHom.ker g.toRingHom
  let : Module.Finite (TrivSqZeroExt A M) J :=
    Module.Finite.iff_fg.mpr (Algebra.FinitePresentation.ker_fG_of_surjective g hg)
  let : Module.Finite A (TrivSqZeroExt A M) := square_finite A M
  have ht : (J.restrictScalars A).FG := Module.Finite.iff_fg.mp
    (Module.Finite.trans (TrivSqZeroExt A M) J)
  have he : (J.restrictScalars A).map (TrivSqZeroExt.sndHom A M) = LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change g y = 0 at hy
      exact (TrivSqZeroExt.snd_map f y).symm.trans (congrArg TrivSqZeroExt.snd hy)
    · intro hx
      refine ⟨TrivSqZeroExt.inr x, ?_, rfl⟩
      change TrivSqZeroExt.map f (TrivSqZeroExt.inr x) = 0
      rw [TrivSqZeroExt.map_inr, LinearMap.mem_ker.mp hx, TrivSqZeroExt.inr_zero]
  rw [← he]
  exact ht.map _

theorem saturated_kernel (f : M →ₗ[A] N) : (LinearMap.ker f).FG := by
  rw [← LinearMap.ker_rangeRestrict]
  exact saturated_kernel_surjective V f.rangeRestrict
    (LinearMap.range_eq_top.mp f.range_rangeRestrict)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
