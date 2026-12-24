import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LiteralParentTransfer
import Papers.WP.Proof.Combinatorics.RootedTransfer.Physical
import Papers.WP.Proof.Local.TwoRootSkeleton.Skeleton

/-! The original ordered-slot coefficient bound on the full physical box. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open Set
open scoped BigOperators Classical

namespace WP.V5.Stage1.BoundaryGraph

open WP.External WP.RandomGeometry WP.V5.Stage1.GraphCoefficient

/-- Apply the endpoint-uniform comparison to the complete genus sum,
with exactly the boundary-series numerator used by the original cut law. -/
theorem literal_full_parent_boundary_transfer (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) {b : ℕ} (p : Fin b → ℕ)
    (hp : ∀ i, 1 ≤ p i) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      ∀ (g d a₀ n : ℕ) (L : ∀ i, Fin (p i) → ℝ),
      (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) →
      2*d+b+16 ≤ g → a₀ ≤ n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      let x := primitiveSaddleX g n
      x ∈ Ioo (0 : ℝ) xCritical ∧
        PowerSeries.coeff (n-a₀) (boundaryGraphSeries P G p L g d) /
            WP.realCoeff (iteratedDeriv 1 (WP.Phi P g)) (n-1) ≤
          C*x^((a₀ : ℤ)-1) *
            (boundaryGraphValue P G p L g d x / markedF P g 1 x) := by
  obtain ⟨C,M,hC,hM,hBound⟩ := literal_parent_boundary_transfer P G b p hp L₀ hL₀
  refine ⟨C,M,hC,hM,?_⟩
  intro g d a n L hL hg ha hsize
  let project : (Fin b → Fin (g+1)) → (Fin b → ℕ) := fun y i => (y i).val
  let A := (genusAllocations b g d).image project
  have hA (y) (hy : y ∈ A) : ∑ i, y i = g-d := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hz).2
  have hMap : Function.Injective project := by
    intro y z heq
    funext i
    exact Fin.ext (congrFun heq i)
  have hSeries : allocatedBoundarySeries P G p L A =
      boundaryGraphSeries P G p L g d := by
    unfold allocatedBoundarySeries boundaryGraphSeries A
    rw [Finset.sum_image (fun _ _ _ _ heq => hMap heq)]
  have hValue : allocatedBoundaryValue P G p L A (primitiveSaddleX g n) =
      boundaryGraphValue P G p L g d (primitiveSaddleX g n) := by
    unfold allocatedBoundaryValue boundaryGraphValue
    rw [hSeries]
  simpa only [hSeries,hValue] using hBound g d a n L A hL hA hg ha hsize

end WP.V5.Stage1.BoundaryGraph

namespace WP.V5.Stage1.PairKernelFold

open WP.Critical WP.External WP.RandomGeometry WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedTransfer
open WP.V5.Stage1.BoundaryGraph

/-- The T.4 upper bound for the same two physical slot lists and the
coefficient present in the actual ordered WP expectation. Its constant
precedes all parent genera, cusp counts and physical edge choices. -/
theorem original_ordered_two_root_boundary_transfer (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let D := genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h
    let a := d (selectedRoots p 0) + d (selectedRoots p 1)
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      ∀ (g n : ℕ) (x : Fin (Fintype.card p.Edge) → ℝ),
      (∀ j, x j ∈ Icc (0 : ℝ) L₀) →
      2*D+(Finset.univ \ U).card+16 ≤ g → a ≤ n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ):ℝ) →
      let s := primitiveSaddleX g n
      s ∈ Ioo (0 : ℝ) xCritical ∧
        PowerSeries.coeff (n-a)
            (boundaryGraphSeries P G (outsideDegrees T U) (outsideLengths T U x) g D) /
            WP.realCoeff (iteratedDeriv 1 (WP.Phi P g)) (n-1) ≤
          C*s^((a : ℤ)-1) *
            (boundaryGraphValue P G (outsideDegrees T U) (outsideLengths T U x) g D s /
              markedF P g 1 s) := by
  let T := twoRootSkeleton p (Equiv.refl _)
  let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
  have hU : U.Nonempty := ⟨selectedRoots p 0, Finset.mem_insert_self _ _⟩
  obtain ⟨C,M,hC,hM,hB⟩ :=
    literal_full_parent_boundary_transfer P G (outsideDegrees T U)
      (outsideDegrees_positive T hConn U hU) L₀ hL₀
  refine ⟨C,M,hC,hM,?_⟩
  intro g n x hx hg hn hsize
  exact hB g _ _ n (outsideLengths T U x) (outsideLengths_box T U x L₀ hx) hg hn hsize

end WP.V5.Stage1.PairKernelFold
