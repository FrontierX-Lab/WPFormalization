import Papers.WP.Proof.AlgebraicGeometry.ActualPowerChartCoordinates
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback
import Mathlib.Data.Nat.Factorial.Basic

/-! A single high homogeneous degree gives closed affine coordinate
charts on the actual proper section Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  (G : ℕ → Submodule R A) [GradedAlgebra G]

private abbrev scalars (s : A) : R →+* Away G s :=
  (fromZeroRingHom G _).comp (algebraMap R (G 0))

local instance (r : A) : Algebra R (Away G r) := (scalars G r).toAlgebra

private theorem chart_finiteType [LocallyOfFiniteType (gradedProjToCoefficients G)]
    {d : ℕ} {s : A} (hs : s ∈ G d) (hd : 0 < d) : (scalars G s).FiniteType := by
  have h : Proj.awayι G s hs hd ≫ gradedProjToCoefficients G =
      Spec.map (CommRingCat.ofHom (scalars G s)) := by
    rw [gradedProjToCoefficients, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (scalars G s))).mp
  rw [← h]
  infer_instance

/-- A finite standard affine cover whose coordinate ratios have literally
one common degree. -/
structure ActualProjUniformSpanningCharts (d : ℕ) where
  index : Type
  finiteIndex : Finite index
  chartDegree : index → ℕ
  generator : index → A
  degreePositive : ∀ i, 0 < chartDegree i
  generator_mem : ∀ i, generator i ∈ G (chartDegree i)
  power : index → ℕ
  powerPositive : ∀ i, 0 < power i
  powerDegree : ∀ i, power i • chartDegree i = d
  covers : ∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (generator i)
  generatingCoordinates : ∀ i {κ : Type} (v : κ → G (power i • chartDegree i)),
    Submodule.span R (Set.range v) = ⊤ →
      Function.Surjective (MvPolynomial.aeval (R := R) (fun j =>
        Away.mk G (generator_mem i) (power i) (v j).val (v j).property))

private theorem common_degree_power {d k B : ℕ} (hd : 0 < d) (h : max 1 k * d ≤ B) :
    ∃ e, 0 < e ∧ k ≤ e ∧ e • d = B.factorial := by
  have h₁ : 0 < max 1 k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have h₂ := (Nat.le_mul_of_pos_left d h₁).trans h
  obtain ⟨e, he⟩ := Nat.dvd_factorial hd h₂
  have hm : max 1 k * d ≤ e * d := by
    rw [Nat.mul_comm e d, ← he]
    exact h.trans (Nat.self_le_factorial B)
  have hx : max 1 k ≤ e := Nat.le_of_mul_le_mul_right hm hd
  refine ⟨e, Nat.zero_lt_one.trans_le ((le_max_left _ _).trans hx),
    (le_max_right _ _).trans hx, ?_⟩
  rw [smul_eq_mul, Nat.mul_comm, ← he]

set_option maxHeartbeats 1500000 in
-- Make all degree choices on the same finite standard cover before picking any basis.
/-- On an actual quasi-compact finite-type Proj, the degree can be chosen
before picking any generating system of its homogeneous component. -/
theorem exists_actualProjUniformSpanningCharts [CompactSpace (Proj G)]
    [LocallyOfFiniteType (gradedProjToCoefficients G)] (m : ℕ) :
    ∃ d, m ≤ d ∧ 0 < d ∧ Nonempty (ActualProjUniformSpanningCharts G d) := by
  classical
  let U := Proj.affineOpenCover G
  let D (x : Proj G) := (U.idx x).1.val
  let s (x : Proj G) := (U.idx x).2.val
  have hD (x : Proj G) : 0 < D x := (U.idx x).1.property
  have hS (x : Proj G) : s x ∈ G (D x) := (U.idx x).2.property
  have hx (x : Proj G) : x ∈ Proj.basicOpen G (s x) := by
    rw [← Proj.opensRange_awayι G (s x) (hS x) (hD x)]
    exact U.covers x
  have hCover : Set.univ ⊆ ⋃ x, (Proj.basicOpen G (s x) : Set (Proj G)) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (Proj.basicOpen G (s x) : Set (Proj G)))
    (fun x => (Proj.basicOpen G (s x)).isOpen) hCover
  choose k hk using fun x : Proj G =>
    exists_actualProjChart_surjectiveCoordinates (hS x) (chart_finiteType G (hS x) (hD x))
  let B := max m (t.sup fun x => max 1 (k x) * D x)
  choose e he hMin hEq using fun x : t => common_degree_power (hD x)
    (show max 1 (k x) * D x ≤ B from
      (Finset.le_sup (f := fun y => max 1 (k y) * D y) x.property).trans (le_max_right _ _))
  refine ⟨B.factorial, (le_max_left _ _).trans (Nat.self_le_factorial B), Nat.factorial_pos _, ?_⟩
  refine ⟨{ index := t
            finiteIndex := inferInstance
            chartDegree := fun x => D x.val
            generator := fun x => s x.val
            degreePositive := fun x => hD x.val
            generator_mem := fun x => hS x.val
            power := e
            powerPositive := he
            powerDegree := hEq
            covers := fun x => ?_
            generatingCoordinates := fun x _ v hv => hk x.val _ (hMin x) v hv }⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨⟨y, hy⟩, hxy⟩

end WP.AlgebraicGeometry.MarkedCurves
