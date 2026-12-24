import Papers.WP.Proof.Combinatorics.RootedSkeleton.Monomial

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedSkeleton
open WP.External WP.Critical WP.Task2.CoefficientsWindows WP.V5.Stage1.SkeletonSeries

/-- Per-assignment actual stable WP kernel, reusing the exact component
volume and factorial identities from the complete unrooted series package. -/
lemma assignment_raw_product (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q n : ℕ} (S : CutSkeleton r q) (a : Fin q → ℕ) (sigma : Fin n → Fin q)
    (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (∏ i, ((cutCuspHistogram sigma i).factorial : ℝ)*PowerSeries.coeff (cutCuspHistogram sigma i)
      (rawBoundarySeries P G (a i) (S.degree i) (physicalLengths S x i)))=
      if (∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)) then
        (S.cutData a sigma).volumeProduct G x else 0 := by
  by_cases hs : ∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)
  · rw [ite_eq_left hs]
    unfold MulticurveCutData.volumeProduct
    apply Finset.prod_congr rfl
    intro i _
    rw [factorial_mul_raw_coeff,ite_eq_left ((stable_iff S a sigma i).mp (hs i))]
    exact (actual_component_volume S P G a sigma x hx i (hs i)).symm
  · rw [ite_eq_right hs]
    obtain ⟨i,hi⟩ := not_forall.mp hs
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [factorial_mul_raw_coeff,ite_eq_right (fun h => hi ((stable_iff S a sigma i).mpr h))]

/-- Complete actual original label sum with distinguished inherited cusp
counts fixed EXACTLY, before extracting the corresponding monomials. -/
theorem actual_root_cusp_label_sum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (a d : Fin q → ℕ) (U : Finset (Fin q))
    (n : ℕ) (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (∑ sigma : Fin n → Fin q,
      if ((∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)) ∧
        (∀ i∈U, cutCuspHistogram sigma i=d i)) then (S.cutData a sigma).volumeProduct G x else 0)=
      (n.factorial : ℝ)*PowerSeries.coeff n
        (∏ i, fixedRootSeries U d (fun i => rawBoundarySeries P G (a i) (S.degree i) (physicalLengths S x i)) i) := by
  rw [←cutCuspLabels_series_coeff n q (fixedRootSeries U d
    (fun i => rawBoundarySeries P G (a i) (S.degree i) (physicalLengths S x i)))]
  apply Finset.sum_congr rfl
  intro sigma _
  rw [product_fixed_coeff,assignment_raw_product P G S a sigma x hx]
  by_cases hr : ∀ i∈U, cutCuspHistogram sigma i=d i <;>
    by_cases hs : ∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i) <;> simp [hr,hs]

/-- Exact inherited factorial prefactor and outside coefficient, including
n<a0. The roots may be empty or exhaust the entire finite vertex set. -/
theorem actual_root_cusp_sum_raw_extracted (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (a d : Fin q → ℕ) (U : Finset (Fin q))
    (hRoot : ∀ i∈U, Stable (a i) (S.degree i+d i)) (n : ℕ)
    (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (∑ sigma : Fin n → Fin q,
      if ((∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)) ∧
        (∀ i∈U, cutCuspHistogram sigma i=d i)) then (S.cutData a sigma).volumeProduct G x else 0)=
      if (∑ i∈U, d i)≤n then
        ((n.factorial : ℝ)/(∏ i∈U, ((d i).factorial : ℝ)))*
        (∏ i∈U, wpVolume G (a i) (S.degree i+d i)
          (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i)))*
        PowerSeries.coeff (n-(∑ i∈U, d i))
          (∏ i∈Finset.univ\U, rawBoundarySeries P G (a i) (S.degree i) (physicalLengths S x i))
      else 0 := by
  rw [actual_root_cusp_label_sum P G S a d U n x hx,fixedRootSeries_product_coeff]
  by_cases hN : (∑ i∈U, d i)≤n
  · rw [ite_eq_left hN,ite_eq_left hN]
    have hprod : (∏ i∈U, PowerSeries.coeff (d i)
        (rawBoundarySeries P G (a i) (S.degree i) (physicalLengths S x i)))=
        (∏ i∈U, wpVolume G (a i) (S.degree i+d i)
          (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i)))/
        (∏ i∈U, ((d i).factorial : ℝ)) := by
      rw [←Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [rawBoundarySeries,PowerSeries.coeff_mk,ite_eq_left (hRoot i hi)]
    rw [hprod]
    ring
  · rw [ite_eq_right hN,ite_eq_right hN,mul_zero]

end WP.V5.Stage1.RootedSkeleton
