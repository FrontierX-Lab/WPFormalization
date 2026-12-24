import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTargetNormal

/-! A uniform monic equation on the entire integral closure, even with reducible source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open Polynomial

variable {A D E : Type} [CommRing A] [CommRing D] [CommRing E] [Algebra A D] [Algebra A E]

theorem bounded_integral_degree [IsDomain A] [IsIntegrallyClosed A]
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] [IsScalarTower A F E] [Module.Finite F E]
    (g : D →ₐ[A] E) (hg : Function.Injective g) (x : D) (hx : _root_.IsIntegral A x) :
    ∃ p : A[X], p.Monic ∧ p.natDegree ≤ Module.finrank F E ∧ aeval x p = 0 := by
  obtain ⟨q, hq, hq'⟩ := hx
  change aeval x q = 0 at hq'
  have hd : minpoly F (g x) ∣ q.map (algebraMap A F) :=
    minpoly.dvd F (g x) (by rw [aeval_map_algebraMap, aeval_algHom_apply, hq', map_zero])
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F hq hd
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) (g x))
  rw [hm.leadingCoeff, C_1, mul_one] at hp
  have hpm : p.Monic := monic_of_injective (IsFractionRing.injective A F) (hp.symm ▸ hm)
  refine ⟨p, hpm, ?_, hg ?_⟩
  · rw [← hpm.natDegree_map (algebraMap A F), hp]
    exact minpoly.natDegree_le _
  rw [map_zero, ← aeval_algHom_apply, ← aeval_map_algebraMap F, hp, minpoly.aeval]


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
