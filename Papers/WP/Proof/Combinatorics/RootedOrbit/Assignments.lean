import Papers.WP.Proof.Combinatorics.RootedGenus.Source
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedOrbit
open WP.External WP.Critical WP.V5.Stage1.RootedGenus
variable {r q n : ℕ}

/-- Genuine finite product of the COMPLETE original Euler genus family and
ALL individually labelled cusp assignments. No class count is postulated. -/
def assignments (_S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ) (g n : ℕ) :
    Finset ((Fin q → ℕ)×(Fin n → Fin q)) :=
  (completeGenusFamily r U h g).product Finset.univ

/-- Literal stable original component WP kernel, with inherited root cusp
counts exact; invalid assignments contribute zero only by this constraint. -/
def assignmentWeight (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (d : Fin q → ℕ)
    (x : Fin r → ℝ) (t : (Fin q → ℕ)×(Fin n → Fin q)) : ℝ :=
  if ((∀ i, Stable ((S.cutData t.1 t.2).genus i) ((S.cutData t.1 t.2).boundaryCount i)) ∧
    (∀ i∈U, cutCuspHistogram t.2 i=d i)) then (S.cutData t.1 t.2).volumeProduct G x else 0

lemma assignmentWeight_nonneg (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (d : Fin q → ℕ)
    (x : Fin r → ℝ) (t : (Fin q → ℕ)×(Fin n → Fin q)) :
    0≤assignmentWeight P G S U d x t := by
  unfold assignmentWeight
  split_ifs
  · unfold MulticurveCutData.volumeProduct
    exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  · exact le_rfl

lemma assignments_sum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (x : Fin r → ℝ) :
    (∑ t∈assignments S U h g n, assignmentWeight P G S U d x t)=jointKernel P G S U h d g n x := by
  unfold assignments
  simpa only [Finset.product_eq_sprod,jointKernel,rootCuspKernel,assignmentWeight] using
    (Finset.sum_product (completeGenusFamily r U h g) (Finset.univ : Finset (Fin n → Fin q))
      (fun t => assignmentWeight P G S U d x t))

end WP.V5.Stage1.RootedOrbit
