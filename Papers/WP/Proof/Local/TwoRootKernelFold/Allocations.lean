import Papers.WP.Proof.Local.TwoRootKernelFold.Kernel
import Papers.WP.Proof.Combinatorics.RootedOrbit.Assignments

/-! ALL original genus/cusp arrays, restricted by their exact Euler and
selected-root values, are the existing complete finite jointKernel.
No extra genus box, number of cusp labellings, or profile count is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedOrbit
open WP.V5.Stage1.BoundaryGraph
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

/-- The exact pre-existing complete finite assignment family, with its
actual cut volume weight, sums to the SAME jointKernel in NN form. -/
theorem complete_assignment_weight_tsum {r q : ℕ} (S : CutSkeleton r q)
    (U : Finset (Fin q)) (h d : Fin q→ℕ) (g n : ℕ) (x : Fin r→ℝ) :
    (∑'a : (Fin q→ℕ)×(Fin n→Fin q),
      if a∈assignments S U h g n then ENNReal.ofReal (assignmentWeight P G S U d x a) else 0)=
      ENNReal.ofReal (jointKernel P G S U h d g n x):=by
  calc
    _=∑a∈assignments S U h g n,ENNReal.ofReal (assignmentWeight P G S U d x a):=by
      rw [tsum_eq_sum (s:=assignments S U h g n) (fun a ha=>ite_eq_right ha)]
      apply Finset.sum_congr rfl
      intro a ha
      exact ite_eq_left ha
    _=ENNReal.ofReal (∑a∈assignments S U h g n,assignmentWeight P G S U d x a):=
      (ENNReal.ofReal_sum_of_nonneg (fun a _=>assignmentWeight_nonneg P G S U d x a)).symm
    _=_:=congrArg ENNReal.ofReal (assignments_sum P G S U h d g n x)

/-- Exact actual Euler, all selected root genera, all stable components,
and the individually labelled cusp histogram are retained in the joint
allocation sum. The connectedness hypothesis is the original skeleton's. -/
theorem original_euler_allocation_tsum {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (h d : Fin q→ℕ) (g n : ℕ) (x : Fin r→ℝ) :
    (∑'a : (Fin q→ℕ)×(Fin n→Fin q),
      if ((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+r+1=g+q) ∧
          (∀i,WP.Stable ((S.cutData a.1 a.2).genus i) ((S.cutData a.1 a.2).boundaryCount i)) ∧
          (∀i∈U,cutCuspHistogram a.2 i=d i) then
        ENNReal.ofReal ((S.cutData a.1 a.2).volumeProduct G x) else 0)=
      ENNReal.ofReal (jointKernel P G S U h d g n x):=by
  rw [←complete_assignment_weight_tsum]
  apply tsum_congr
  intro a
  have hm : a∈assignments S U h g n ↔
      (∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+r+1=g+q:=by
    simp only [assignments,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_univ,and_true,
      completeGenusFamily_exact S hS U h g a.1]
  by_cases hgen : a∈assignments S U h g n
  · have hg:=hm.mp hgen
    rw [ite_eq_left hgen]
    by_cases hc :
        (∀i,WP.Stable ((S.cutData a.1 a.2).genus i) ((S.cutData a.1 a.2).boundaryCount i)) ∧
          (∀i∈U,cutCuspHistogram a.2 i=d i)
    · have hgood : ((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+r+1=g+q) ∧
          (∀i,WP.Stable ((S.cutData a.1 a.2).genus i) ((S.cutData a.1 a.2).boundaryCount i)) ∧
          (∀i∈U,cutCuspHistogram a.2 i=d i):=⟨hg,hc⟩
      simp only [assignmentWeight,ite_eq_left hc,ite_eq_left hgood]
    · have hn : ¬(((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+r+1=g+q) ∧
          (∀i,WP.Stable ((S.cutData a.1 a.2).genus i) ((S.cutData a.1 a.2).boundaryCount i)) ∧
          (∀i∈U,cutCuspHistogram a.2 i=d i)):=fun hh=>hc hh.2
      simp only [assignmentWeight,ite_eq_right hc,ite_eq_right hn,ENNReal.ofReal_zero]
  · have hn : ¬(((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+r+1=g+q) ∧
          (∀i,WP.Stable ((S.cutData a.1 a.2).genus i) ((S.cutData a.1 a.2).boundaryCount i)) ∧
          (∀i∈U,cutCuspHistogram a.2 i=d i)):=fun hh=>hgen (hm.mpr hh.1)
    rw [ite_eq_right hgen,ite_eq_right hn]

end WP.V5.Stage1.PairKernelFold
