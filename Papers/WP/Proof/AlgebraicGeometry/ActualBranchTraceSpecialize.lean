import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceChartFree
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceNodeCover
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceEtale
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceChartReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLocalCriterion
/-! Specializing trace bounds for the two local projections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function TensorProduct Polynomial IsLocalRing
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra V R] [Algebra R S]
    [Algebra V[X] R] [IsScalarTower V V[X] R] (M : Submonoid V[X]) [IsLocalization M R]
    (hz : ∀ p : V[X], algebraMap R S (algebraMap V[X] R p) = 0 ↔
      p ∈ Ideal.map C (maximalIdeal V))

variable {B : Type} [CommRing B] [Algebra R B] [Module.Finite R B] [IsReduced B]
    [IsDomain R] [IsDomain S] [IsLocalRing R] [ValuationRing S]
    [Algebra.HasGoingDown R B] [IsReduced (S ⊗[R] B)]
    (hs : Surjective (algebraMap R S))
    [CharZero S] {L : Type} [CommRing L] [Algebra R L]
    [IsLocalization (Algebra.algebraMapSubmonoid R V⁰) L]
    (hi : Injective (algebraMap R L))

include M hz hs hi

theorem smooth_special [IsDomain L] [Algebra ℚ L] [IsDedekindDomain (L ⊗[R] B)]
    {t : R} (ht : t ≠ 0)
    [Algebra.FormallyUnramified (Localization.Away (algebraMap R L t))
      (Localization.Away (algebraMap R L t) ⊗[L] (L ⊗[R] B))] :
    ∀ f : Dual S (S ⊗[R] B), ∃ x, ∀ y, Algebra.trace S _ (x*y) = algebraMap R S t * f y := by
  let _ : Free R B := chart_free M hz hs
  have h : Clears S ((1 : S) ⊗ₜ[R] (algebraMap R B t)) := by
    apply chart_clears M hz hs hi
    rw [Algebra.algebraMap_eq_smul_one, ← smul_tmul, Algebra.smul_def, mul_one]
    exact smooth_generic (B := L ⊗[R] B) _ (fun e => ht (hi (e.trans (map_zero _).symm)))
  intro f
  obtain ⟨x,hx⟩ := h f
  refine ⟨x,fun y => ?_⟩
  rw [hx, Algebra.algebraMap_eq_smul_one (R := R) (A := B), ← smul_tmul, Algebra.smul_def,
    mul_one]
  change f (algebraMap S _ (algebraMap R S t) * y) = _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent IntegralCover

theorem node_special {P : Type} [CommRing P] [Algebra V P] (d : V)
    [Algebra P L] [Algebra P (NodeRing V d)]
    [IsScalarTower V P (NodeRing V d)]
    [Algebra (L ⊗[P] NodeRing V d) (L ⊗[R] B)]
    [IsScalarTower L (L ⊗[P] NodeRing V d) (L ⊗[R] B)]
    [Algebra.FormallyUnramified (L ⊗[P] NodeRing V d) (L ⊗[R] B)]
    (x : P) (hx : algebraMap P (NodeRing V d) x = nodeX d + nodeY d)
    {q : B} (hq : (1 : L) ⊗ₜ[R] q =
      algebraMap (L ⊗[P] NodeRing V d) (L ⊗[R] B) (1 ⊗ₜ[P] (nodeX d - nodeY d))) :
    Clears S ((1 : S) ⊗ₜ[R] q) := by
  let _ : Free R B := chart_free M hz hs
  apply chart_clears M hz hs hi
  rw [hq]
  exact node_cover d x hx

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
