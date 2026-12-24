import Papers.WP.Proof.AlgebraicGeometry.ActualBranchQuadraticSpan

/-! Projection to x + y is finite on the node, including the closed double point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial

variable {R : Type} [CommRing R] (d : R)

abbrev nodeX : NodeRing R d :=
  Ideal.Quotient.mk (NodeTensor.equationIdeal R d) (innerX R)

abbrev nodeY : NodeRing R d :=
  Ideal.Quotient.mk (NodeTensor.equationIdeal R d) (outerY R)

theorem node_product : nodeX d * nodeY d = algebraMap R (NodeRing R d) d := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk (NodeTensor.equationIdeal R d) (innerX R) *
    Ideal.Quotient.mk _ (outerY R) - Ideal.Quotient.mk _ (C (C d)) = 0
  rw [← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton (NodeTensor.equation R d))

theorem node_finite (S : Type) [CommRing S] [Algebra R S] [Algebra S (NodeRing R d)]
    [IsScalarTower R S (NodeRing R d)]
    (s : S) (hs : algebraMap S (NodeRing R d) s = nodeX d + nodeY d) :
    Module.Finite S (NodeRing R d) := by
  let B := NodeRing R d
  let M := Submodule.span S ({1, nodeX d} : Set B)
  have hd : algebraMap S B (algebraMap R S d) = nodeX d * nodeY d := by
    rw [← IsScalarTower.algebraMap_apply R S B, node_product]
  have hm : Submodule.span R (Set.range (nodeBasis R d)) ≤ M.restrictScalars R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := Int.eq_nat_or_neg i
    rcases hn with rfl | rfl
    · rw [nodeBasis_apply, axisMonomial_nat, map_pow]
      exact (quadratic_powers hs hd n).1
    · rw [nodeBasis_apply, axisMonomial_neg_nat, map_pow]
      exact (quadratic_powers hs hd n).2
  rw [Module.Basis.span_eq] at hm
  have ht : M = ⊤ := top_unique
    (fun x _ => hm (show x ∈ (⊤ : Submodule R B) from trivial))
  apply Module.Finite.of_fg_top
  rw [← ht]
  exact Submodule.fg_span (Set.finite_insert.mpr (Set.finite_singleton _))

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
