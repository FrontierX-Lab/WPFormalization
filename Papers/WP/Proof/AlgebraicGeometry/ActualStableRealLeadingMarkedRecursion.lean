import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedCuffs

/-! From pointwise marked gap decompositions and physical FN cut charts to the volume recursion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

namespace Fixed

def lengthSeries {S : Fixed} (g n : ℕ)
    (A : ℕ → S.X → ℝ≥0∞) (B : S.X → ℝ≥0∞)
    (C : ℕ → Finset ℕ → S.X → ℝ≥0∞) (z : S.X) :=
  (∑ j ∈ Finset.range n, A j z) + (2 : ℝ≥0∞)⁻¹ * B z +
    (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (g + 1), ∑ I ∈ (Finset.range n).powerset, C k I z

def LocalCut (S : Fixed) (g : ℕ) (x : ℝ) (L : List ℝ) : Prop :=
  ∃ (A : ℕ → S.X → ℝ≥0∞) (B : S.X → ℝ≥0∞) (C : ℕ → Finset ℕ → S.X → ℝ≥0∞),
    (∀ j < L.length, S.Presented ray (exterior g j L) (edge x L[j]!) (A j)) ∧
    S.Presented quadrant (nonseparating g L) (inside x) B ∧
    (∀ k ≤ g, ∀ I ⊆ Finset.range L.length, S.Presented quadrant
      (separating g k (fun i => decide (i ∈ I)) L) (inside x) (C k I)) ∧
    ∀ z, lengthSeries (S := S) g L.length A B C z = ENNReal.ofReal x

theorem LocalCut.total {S : Fixed} {x : ℝ} {L : List ℝ}
    (D : LocalCut S g x L) (hx : 0 < x) :
    L.prod * (x * (S.ν univ).toReal) = rawPieces g x L := by
  obtain ⟨A, B, C, hA, hB, hC, h⟩ := D
  obtain ⟨σ, hσ, hr⟩ := S.section_exists
  have t : S.Contribution σ L.prod (lengthSeries (S := S) g L.length A B C)
      (rawPieces g x L) := by
    refine ((Contribution.sum _ A (fun j => rawCuff g j x L) fun j hj =>
      exterior_term hσ hr hx (Finset.mem_range.mp hj) (hA j (Finset.mem_range.mp hj))).add
      (nonseparating_term hσ hr hx hB).half).add ?_
    refine Contribution.half (Contribution.sum _
      (fun k z => ∑ I ∈ (Finset.range L.length).powerset, C k I z)
      (fun k => ∑ I ∈ (Finset.range L.length).powerset,
        rawParts g k (fun i => decide (i ∈ I)) x L) fun k hk => ?_)
    refine Contribution.sum _ (C k) (fun I => rawParts g k (fun i => decide (i ∈ I)) x L)
      fun I hi => separating_term hσ hr hx _ (hC k ?_ I (Finset.mem_powerset.mp hi))
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have he := t.2
  simp only [h, lintegral_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le] at he
  exact he (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))

end Fixed

def surface (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (hx : 0 < x)
    (L : List ℝ) (hL : ∀ t ∈ L, 0 < t) : Fixed :=
  ⟨g, (x :: L).length, by unfold WP.Stable; omega, (x :: L).get, by
    intro i
    have hp : ∀ t ∈ x :: L, 0 < t := by simpa [hx] using hL
    exact (hp _ (List.get_mem _ _)).le⟩

def MarkedDecomposition : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), (surface g hg x hx L hL).LocalCut g x L

theorem MarkedDecomposition.length (d : MarkedDecomposition) : LengthRecursion := by
  intro g hg x L hl hx hL
  have H := (d g hg x L hl hx hL).total hx
  rw [Fixed.measure_volume] at H
  rw [mass, ite_eq_left (by omega : 2 < 2 * g + (x :: L).length), List.prod_cons,
    mul_comm x, mul_assoc]
  exact H

theorem MarkedDecomposition.sorted (d : MarkedDecomposition) (h : PhysicalApproximation) :
    SortedDVV :=
  d.length.sorted h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
