import Papers.WP.Proof.Combinatorics.RootedOrbit.Normalized
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LiteralParentTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedTransfer
open WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient

/-- The literal same finite exterior genus family, reindexed to natural
vectors for the existing arbitrary-allocation coefficient-transfer theorem. -/
def naturalGenusFamily (b g d : ℕ) : Finset (Fin b → ℕ) :=
  (genusAllocations b g d).image (fun a => fun i => (a i).val)

lemma val_injective (b g : ℕ) :
    Function.Injective (fun a : Fin b → Fin (g+1) => fun i => (a i).val) := by
  intro a c he
  funext i
  exact Fin.ext (congrFun he i)

lemma naturalGenusFamily_sum (b g d : ℕ) (a : Fin b → ℕ) (ha : a∈naturalGenusFamily b g d) :
    (∑ i, a i)=g-d := by
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
  exact (Finset.mem_filter.mp hc).2

lemma naturalGenusFamily_series (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g d : ℕ) :
    allocatedBoundarySeries P G p L (naturalGenusFamily b g d)=boundaryGraphSeries P G p L g d := by
  unfold allocatedBoundarySeries naturalGenusFamily boundaryGraphSeries
  exact Finset.sum_image (fun a _ c _ he => val_injective b g he)

lemma naturalGenusFamily_value (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g d : ℕ) (x : ℝ) :
    allocatedBoundaryValue P G p L (naturalGenusFamily b g d) x=boundaryGraphValue P G p L g d x := by
  rw [allocatedBoundaryValue,boundaryGraphValue,naturalGenusFamily_series]

end WP.V5.Stage1.RootedTransfer
