import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGaloisComponents

/-! Descent of normalization finiteness along a finite extension in characteristic zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable (A L E : Type) [CommRing A] [Algebra ℂ A] [Field L] [Field E]
    [Algebra A L] [Algebra A E] [Algebra L E] [IsScalarTower A L E]

theorem trace_descent [FiniteDimensional L E] [Module.Finite A (integralClosure A E)] :
    Module.Finite A (integralClosure A L) := by
  let T := ((Algebra.trace L E).restrictScalars A).domRestrict
    (integralClosure A E).toSubmodule
  let T' : integralClosure A E →ₗ[A] integralClosure A L :=
    T.codRestrict (integralClosure A L).toSubmodule (fun x =>
      Algebra.isIntegral_trace (L := L) x.property)
  apply Module.Finite.of_surjective T'
  intro x
  let n := Module.finrank L E
  let c := algebraMap ℂ A (n : ℂ)⁻¹
  have hc : (n : A) * c = 1 := by
    have hn : 0 < n := Module.finrank_pos
    unfold c
    rw [← map_natCast (algebraMap ℂ A), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), map_one]
  let y := algebraMap A L c * x.val
  have hy : _root_.IsIntegral A y := (isIntegral_algebraMap).mul x.property
  have hz : _root_.IsIntegral A (algebraMap L E y) :=
    hy.map (IsScalarTower.toAlgHom A L E)
  refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
  change Algebra.trace L E (algebraMap L E y) = x.val
  rw [Algebra.trace_algebraMap]
  change n • (algebraMap A L c * x.val) = x.val
  rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap A L), ← map_mul, hc,
    map_one, one_mul]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
