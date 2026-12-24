import Papers.WP.Proof.Combinatorics.RootedProfile.Orbit
import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.SeriesIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedProfile
open WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ClassifiedCoefficient

/-- Original outside vertex names are retained through a full bijection;
no outside vertex, cusp allocation or genus choice is dropped. -/
def pullbackGenus {a b : ℕ} (e : Fin a ≃ Fin b) (h : Fin b → ℕ) : Fin a → ℕ := fun j => h (e j)

def reindexedAllocations {a b : ℕ} (e : Fin a ≃ Fin b) (A : Finset (Fin b → ℕ)) : Finset (Fin a → ℕ) :=
  A.image (pullbackGenus e)

lemma pullbackGenus_injective {a b : ℕ} (e : Fin a ≃ Fin b) : Function.Injective (pullbackGenus e) := by
  intro h k he
  funext j
  have hj := congrFun he (e.symm j)
  simpa only [pullbackGenus,e.apply_symm_apply] using hj

lemma reindexedAllocations_sum {a b : ℕ} (e : Fin a ≃ Fin b) (A : Finset (Fin b → ℕ))
    (N : ℕ) (hA : ∀ h∈A, (∑ j, h j)=N) (h : Fin a → ℕ) (hh : h∈reindexedAllocations e A) :
    (∑ j, h j)=N := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hh
  exact (Equiv.sum_comp e k).trans (hA k hk)

/-- Exact finite reindexing of all actual boundary volume factors and genus
allocations together. Degrees and physical length arrays travel together. -/
lemma allocatedSeries_reindex (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {a b : ℕ} (e : Fin a ≃ Fin b) (p : Fin b → ℕ) (L : ∀ j, Fin (p j) → ℝ)
    (A : Finset (Fin b → ℕ)) :
    allocatedBoundarySeries P G (fun j => p (e j)) (fun j => L (e j)) (reindexedAllocations e A)=
      allocatedBoundarySeries P G p L A := by
  unfold allocatedBoundarySeries reindexedAllocations
  rw [Finset.sum_image (fun h _ k _ he => pullbackGenus_injective e he)]
  apply Finset.sum_congr rfl
  intro h _
  exact Equiv.prod_comp e (fun j => boundarySeries P G (h j) (p j) (L j))

/-- Actual finite degree/length equality suffices for exact reindexing; this
is a literal array equality, not an integral, estimate or statistical field. -/
lemma allocatedSeries_physical_transport (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {a b : ℕ} (e : Fin a ≃ Fin b) (p : Fin a → ℕ) (L : ∀ j, Fin (p j) → ℝ)
    (q : Fin b → ℕ) (R : ∀ j, Fin (q j) → ℝ) (A : Finset (Fin b → ℕ))
    (hphysical : ∀ j, (⟨p j,L j⟩ : Σ k : ℕ, Fin k → ℝ)=⟨q (e j),R (e j)⟩) :
    allocatedBoundarySeries P G p L (reindexedAllocations e A)=allocatedBoundarySeries P G q R A := by
  calc
    _ = allocatedBoundarySeries P G (fun j => q (e j)) (fun j => R (e j)) (reindexedAllocations e A) := by
      unfold allocatedBoundarySeries
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.prod_congr rfl
      intro j _
      exact congrArg (fun t : Σ k : ℕ, Fin k → ℝ => boundarySeries P G (h j) t.1 t.2) (hphysical j)
    _ = _ := allocatedSeries_reindex P G e q R A

end WP.V5.Stage1.RootedProfile
