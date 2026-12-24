import Papers.WP.Proof.Combinatorics.RootedGenus.Complete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedGenus
open WP.External WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.BoundaryGraph
variable {r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q))

def outsideDegrees : Fin (Finset.univ\U).card → ℕ := fun j => S.degree (outsideEnum U j).val

def outsideLengths (x : Fin r → ℝ) : ∀ j, Fin (outsideDegrees S U j) → ℝ :=
  fun j => physicalLengths S x (outsideEnum U j).val

lemma assembled_root_stable (h d : Fin q → ℕ) (b : Fin (Finset.univ\U).card → ℕ)
    (hs : ∀ i∈U, Stable (h i) (S.degree i+d i)) :
    ∀ i∈U, Stable (assemble U h b i) (S.degree i+d i) := by
  intro i hi
  rw [assemble_root U h b i hi]
  exact hs i hi

/-- Actual selected WP volume factors are independent of outside genus
allocations; this uses ORIGINAL root equality, not an assumed factorization. -/
lemma assembled_root_volume_product (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (h d : Fin q → ℕ) (b : Fin (Finset.univ\U).card → ℕ) (x : Fin r → ℝ) :
    (∏ i∈U, wpVolume G (assemble U h b i) (S.degree i+d i)
      (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i))/
        (2*Real.pi^2)^(dimension (assemble U h b i) (S.degree i+d i)))=
      ∏ i∈U, wpVolume G (h i) (S.degree i+d i)
        (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i))/
          (2*Real.pi^2)^(dimension (h i) (S.degree i+d i)) := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [assemble_root U h b i hi]

/-- Same physical outside slots and complete original vertex reindexing. -/
lemma assembled_outside_series_product (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (h : Fin q → ℕ) (b : Fin (Finset.univ\U).card → ℕ) (x : Fin r → ℝ) :
    (∏ i∈Finset.univ\U, boundarySeries P G (assemble U h b i) (S.degree i) (physicalLengths S x i))=
      ∏ j, boundarySeries P G (b j) (outsideDegrees S U j) (outsideLengths S U x j) := by
  rw [←prod_outside U (fun i => boundarySeries P G (assemble U h b i) (S.degree i) (physicalLengths S x i))]
  apply Finset.prod_congr rfl
  intro j _
  rw [assemble_outside U h b j]
  rfl

end WP.V5.Stage1.RootedGenus
