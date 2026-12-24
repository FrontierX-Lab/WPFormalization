import Papers.WP.Proof.Combinatorics.RootedOrbit.Assignments

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedOrbit
open WP.External WP.Critical WP.V5.Stage1.RootedGenus
variable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q)

lemma original_assignmentWeight
    (o : CutGraphOrbits.Orbits T S (g:=g) (n:=n))
    (U : Finset (Fin q)) (d : Fin q → ℕ)
    (hCusps : ∀ i∈U, cutCuspHistogram (CutGraphOrbits.allocation T S o).2 i=d i)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    assignmentWeight P G S U d x (CutGraphOrbits.allocation T S o)=(T.cut o.val).volumeProduct G x := by
  have hs := (CutGraphOrbits.realization T S o).stable (T.cut_stable o.val)
  rw [assignmentWeight,ite_eq_left ⟨hs,hCusps⟩]
  exact ((CutGraphOrbits.realization T S o).isomorphism.volumeProduct_eq G x hx (T.cut_stable o.val)).symm

/-- Actual original orbit classes inject into ALL original Euler genera and
labelled cusp assignments. Only fixed root genus/cusp restrictions are
imposed. Neither an orbit cardinality nor a class integral is assumed. -/
theorem actual_orbit_sum_le_joint
    (hS : S.Connected) (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (hRoots : ∀ o∈F, ∀ i∈U, (CutGraphOrbits.allocation T S o).1 i=h i)
    (hCusps : ∀ o∈F, ∀ i∈U, cutCuspHistogram (CutGraphOrbits.allocation T S o).2 i=d i)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈F, (T.cut o.val).volumeProduct G x)≤jointKernel P G S U h d g n x := by
  let f := CutGraphOrbits.allocation T S (g:=g) (n:=n)
  have hinj : Function.Injective f := CutGraphOrbits.allocation_injective T S
  have hsub : F.image f ⊆ assignments S U h g n := by
    intro t ht
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    exact (completeGenusFamily_exact S hS U h g (f o).1).mpr
      ⟨hRoots o ho,CutGraphOrbits.allocation_euler T S o⟩
  calc
    _ = ∑ t∈F.image f, assignmentWeight P G S U d x t := by
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
      apply Finset.sum_congr rfl
      intro o ho
      exact (original_assignmentWeight P G H T S o U d (hCusps o ho) x hx).symm
    _ ≤ ∑ t∈assignments S U h g n, assignmentWeight P G S U d x t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => assignmentWeight_nonneg P G S U d x t)
    _ = _ := assignments_sum P G S U h d g n x

end WP.V5.Stage1.RootedOrbit
