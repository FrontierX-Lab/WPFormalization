import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionCharts

/-! The whole fibre of the quadratic projection over the node value consists of one point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R : Type} [CommRing R] (d : R)

abbrev quadraticCoordinate : R[X] →ₐ[R] NodeRing R d := aeval (nodeX d + nodeY d)

theorem constant_at_origin (P : Ideal (NodeRing R d))
    (hx : nodeX d ∈ P) (hy : nodeY d ∈ P) (z : NodeRing R d) :
    ∃ a : R, z - algebraMap R _ a ∈ P := by
  let A := NodeRing R d
  let k := A ⧸ P
  let f := Ideal.Quotient.mkₐ R P
  have h : Submodule.span R (Set.range (nodeBasis R d)) ≤
      (LinearMap.range (Algebra.linearMap R k)).comap f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ∃ a, algebraMap R k a = f (nodeBasis R d i)
    obtain ⟨n, hn⟩ := Int.eq_nat_or_neg i
    rcases hn with rfl | rfl
    · rw [nodeBasis_apply, axisMonomial_nat, map_pow]
      refine ⟨0 ^ n, ?_⟩
      change _ = f (nodeX d ^ n)
      rw [map_pow, map_pow, map_zero,
        show f (nodeX d) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    · rw [nodeBasis_apply, axisMonomial_neg_nat, map_pow]
      refine ⟨0 ^ n, ?_⟩
      change _ = f (nodeY d ^ n)
      rw [map_pow, map_pow, map_zero,
        show f (nodeY d) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy]
  rw [Module.Basis.span_eq] at h
  obtain ⟨a, ha⟩ := h (show z ∈ (⊤ : Submodule R A) from trivial)
  refine ⟨a, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change f (z - algebraMap R _ a) = 0
  rw [map_sub, f.commutes]
  exact sub_eq_zero.mpr ha.symm

theorem quadratic_unique (P Q : Ideal (NodeRing R d)) [Q.IsPrime]
    (hx : nodeX d ∈ P) (hy : nodeY d ∈ P)
    (he : Q.comap (quadraticCoordinate d).toRingHom =
      P.comap (quadraticCoordinate d).toRingHom) : Q = P := by
  let f := quadraticCoordinate d
  have ht (a : R[X]) : f a ∈ Q ↔ f a ∈ P :=
    SetLike.ext_iff.mp he a
  have hb (a : R) : algebraMap R _ a ∈ Q ↔ algebraMap R _ a ∈ P := by
    simpa only [f.commutes] using ht (algebraMap R R[X] a)
  have hs : nodeX d + nodeY d ∈ Q := by
    rw [← show f X = nodeX d + nodeY d from aeval_X _, ht, show f X = _ from aeval_X _]
    exact P.add_mem hx hy
  have hm : nodeX d * nodeY d ∈ Q := by
    rw [node_product, hb, ← node_product]
    exact P.mul_mem_right _ hx
  have hxy : nodeX d ∈ Q ∧ nodeY d ∈ Q := by
    rcases (Ideal.IsPrime.mem_or_mem inferInstance hm) with h | h
    · exact ⟨h, by simpa using Q.sub_mem hs h⟩
    · exact ⟨by simpa using Q.sub_mem hs h, h⟩
  ext z
  obtain ⟨a, h⟩ := constant_at_origin d (Q ⊓ P) ⟨hxy.1, hx⟩ ⟨hxy.2, hy⟩ z
  constructor
  · intro hz
    exact (P.sub_mem_iff_left ((hb a).mp ((Q.sub_mem_iff_right hz).mp h.1))).mp h.2
  · intro hz
    exact (Q.sub_mem_iff_left ((hb a).mpr ((P.sub_mem_iff_right hz).mp h.2))).mp h.1

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
