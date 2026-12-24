import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.Support
import Mathlib.Algebra.Module.Torsion.Basic

/-! Finite modules supported on closed points in a finite-type affine
field chart have finite dimension over their original ground field. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A finite module on an actual finite-type affine chart whose support
consists of closed points is finite over the actual ground field. -/
theorem actualFiniteModule_finiteGround_of_closedSupport
    (K A M : Type) [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] [Module.Finite A M]
    (h : ∀ x ∈ Module.support A M, x.asIdeal.IsMaximal) : Module.Finite K M := by
  let I := Module.annihilator A M
  let C := A ⧸ I
  let π : A →+* C := Ideal.Quotient.mk I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let : Ring.KrullDimLE 0 C := Ring.KrullDimLE.mk₀ fun P hP ↦ by
    let x : PrimeSpectrum A := ⟨P.comap π, hP.comap π⟩
    have hI : I ≤ x.asIdeal := by
      intro a ha
      change π a ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact P.zero_mem
    have hx : x ∈ Module.support A M := Module.mem_support_iff_of_finite.mpr hI
    have hKer : RingHom.ker π ≤ x.asIdeal := by
      intro a ha
      change π a ∈ P
      rw [RingHom.mem_ker.mp ha]
      exact P.zero_mem
    have hM := (h x hx).map_of_surjective_of_ker_le hπ hKer
    rwa [Ideal.map_comap_of_surjective π hπ P] at hM
  let : Module.Finite K C := (Module.finite_iff_krullDimLE_zero K C).mpr inferInstance
  let hT : Module.IsTorsionBySet A M I := Module.isTorsionBySet_annihilator A M
  let : Module C M := hT.module
  let : IsScalarTower A C M := hT.isScalarTower (S := A)
  let : IsScalarTower K C M := hT.isScalarTower (S := K)
  let : Module.Finite C M := Module.Finite.of_restrictScalars_finite A C M
  exact Module.Finite.trans C M

end WP.AlgebraicGeometry.MarkedCurves
