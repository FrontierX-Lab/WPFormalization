import Mathlib.RingTheory.Localization.Integral
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Field.Subfield.Basic

/-! A finite extension of the true fraction field is the fraction field of
an original finite domain model inside that extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable (A K L : Type) [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

set_option maxHeartbeats 1000000 in
-- The original scalar tower and the subalgebra's own localization are retained.
/-- Scaling a field basis by nonzero base elements supplies an actual finite
domain model, inside the given extension, with exactly that fraction field. -/
theorem exists_actualFiniteDomain_fractionModel [Module.Finite K L] :
    ∃ B : Subalgebra A L, Module.Finite A B ∧ IsFractionRing B L := by
  classical
  let v := Module.finBasis K L
  let : Algebra.IsAlgebraic A L := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic K L)
  choose a ha hi using fun i ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := A) (v i)).exists_integral_multiple
  let w := fun i ↦ a i • v i
  let B := Algebra.adjoin A (Set.range w)
  have hB : Module.Finite A B := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range w) (by rintro _ ⟨i, rfl⟩; exact hi i)
  let e : FractionRing B →ₐ[B] L := IsFractionRing.liftAlgHom
    (g := Algebra.ofId B L) (fun _ _ h ↦ Subtype.ext h)
  let U := e.toRingHom.fieldRange
  have hBmem (b : B) : (b : L) ∈ U := RingHom.mem_fieldRange.mpr
    ⟨algebraMap B (FractionRing B) b, e.commutes b⟩
  have hAmem (r : A) : algebraMap A L r ∈ U := hBmem (algebraMap A B r)
  have hKmem (c : K) : algebraMap K L c ∈ U := by
    obtain ⟨r, s, _, h⟩ := IsFractionRing.div_surjective A c
    rw [← h, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact U.div_mem (hAmem r) (hAmem s)
  have hv (i : Fin (Module.finrank K L)) : v i ∈ U := by
    have hwi : w i ∈ U := hBmem ⟨w i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    have hAi : algebraMap A L (a i) ≠ 0 := fun h ↦ ha i
      ((IsFractionRing.injective A K) (by
        apply (algebraMap K L).injective
        rw [← IsScalarTower.algebraMap_apply, h, map_zero, map_zero]))
    have hEq : w i / algebraMap A L (a i) = v i := (div_eq_iff hAi).mpr (by
      change a i • v i = v i * algebraMap A L (a i)
      rw [Algebra.smul_def, mul_comm])
    exact hEq ▸ U.div_mem hwi (hAmem (a i))
  have he : Function.Surjective e := by
    intro z
    suffices hz : z ∈ U from RingHom.mem_fieldRange.mp hz
    rw [← v.sum_repr z]
    exact U.sum_mem fun i _ ↦ by
      rw [Algebra.smul_def]
      exact U.mul_mem (hKmem (v.repr z i)) (hv i)
  exact ⟨B, hB, IsFractionRing.of_algEquiv (AlgEquiv.ofBijective e ⟨e.injective, he⟩)⟩

end WP.AlgebraicGeometry.MarkedCurves
