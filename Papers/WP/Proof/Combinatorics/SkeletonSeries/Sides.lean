import Papers.WP.Proof.Critical.CutSkeletonDegree
import Papers.WP.Proof.Combinatorics.CutBoundary.Volume

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
universe u v
namespace WP.V5.Stage1.SkeletonSeries
open WP.External WP.Critical WP.V5.Local WP.Task2.CoefficientsWindows
variable {r q : ℕ} (S : CutSkeleton r q)

/-- Complete ORIGINAL positive edge-side ordering, independent of all cusp
labels and genus allocations. Loops retain both original formal sides. -/
def sideLab (i : Fin q) : Fin (S.degree i) ≃ {e : Fin r × Fin 2 // S.edgeVertex e=i} :=
  (Fintype.equivFinOfCardEq (by rfl)).symm

def physicalLengths (x : Fin r → ℝ) (i : Fin q) : Fin (S.degree i) → ℝ :=
  fun j => x (sideLab S i j).val.1

lemma cuspCount_histogram {n : ℕ} (a : Fin q → ℕ) (sigma : Fin n → Fin q) (i : Fin q) :
    CutSlot.cuspCount (S.cutData a sigma) i=cutCuspHistogram sigma i := by
  rw [cutCuspHistogram_eq_card,Fintype.card_subtype]
  rfl

/-- The original SAME-G component volume has exactly its physical skeleton
edge slots and its actual original cusp-label histogram. -/
theorem actual_component_volume (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {n : ℕ} (a : Fin q → ℕ) (sigma : Fin n → Fin q) (x : Fin r → ℝ)
    (hx : ∀ e, 0 ≤ x e) (i : Fin q)
    (hs : Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)) :
    wpVolume G ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)
      ((S.cutData a sigma).boundaryLengths x i)=
      wpVolume G (a i) (S.degree i+cutCuspHistogram sigma i)
        (extendBoundaryLengths (S.degree i+cutCuspHistogram sigma i) (physicalLengths S x i)) := by
  have h := CutBoundary.actual_cut_component_volume P G (S.cutData a sigma) i (sideLab S i) x hx hs
  rw [cuspCount_histogram] at h
  exact h

lemma stable_iff {n : ℕ} (a : Fin q → ℕ) (sigma : Fin n → Fin q) (i : Fin q) :
    Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i) ↔
      Stable (a i) (S.degree i+cutCuspHistogram sigma i) := by
  rw [S.boundaryCount_cuspHistogram,Nat.add_comm]
  rfl

end WP.V5.Stage1.SkeletonSeries
