import Papers.WP.Proof.Combinatorics.RootedSkeleton.RawSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedSkeleton
open WP.External WP.Critical WP.Task2.CoefficientsWindows WP.V5.Stage1.SkeletonSeries

/-- The exact signed P-normalization for any selected finite subproduct,
with a complete reindexing and no omitted empty-vertex case. -/
lemma raw_finset_coeff (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {q : ℕ} (V : Finset (Fin q)) (a p : Fin q → ℕ) (L : ∀ i, Fin (p i) → ℝ) (n : ℕ) :
    PowerSeries.coeff n (∏ i∈V, rawBoundarySeries P G (a i) (p i) (L i))=
      (2*Real.pi^2)^((3*(∑ i∈V, (a i : ℤ))+(∑ i∈V, (p i : ℤ))+(n : ℤ)-3*(V.card : ℤ)))*
        PowerSeries.coeff n (∏ i∈V, BoundaryGraph.boundarySeries P G (a i) (p i) (L i)) := by
  let e : Fin V.card ≃ {i // i∈V} := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  have hprod (f : Fin q → PowerSeries ℝ) : (∏ i∈V, f i)=∏ j : Fin V.card, f (e j).val := by
    calc
      _ = ∏ i : {i // i∈V}, f i.val := by simp only [Finset.prod_coe_sort]
      _ = _ := (Equiv.prod_comp e (fun i => f i.val)).symm
  have hsum (f : Fin q → ℤ) : (∑ j : Fin V.card, f (e j).val)=∑ i∈V, f i := by
    calc
      _ = ∑ i : {i // i∈V}, f i.val := Equiv.sum_comp e (fun i => f i.val)
      _ = _ := by simp only [Finset.sum_coe_sort]
  rw [hprod (fun i => rawBoundarySeries P G (a i) (p i) (L i)),
    hprod (fun i => BoundaryGraph.boundarySeries P G (a i) (p i) (L i))]
  have h := raw_product_coeff P G (fun j => a (e j).val) (fun j => p (e j).val)
    (fun j => L (e j).val) n
  rw [hsum (fun i => (a i : ℤ)),hsum (fun i => (p i : ℤ))] at h
  exact h

/-- Complete actual inherited-root cusp constraint and outside normalized
boundary-series coefficient, with the literal n! / product a0_j! factor. -/
theorem actual_root_cusp_sum_normalized (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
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
        ((2*Real.pi^2)^((3*(∑ i∈Finset.univ\U, (a i : ℤ))+
          (∑ i∈Finset.univ\U, (S.degree i : ℤ))+(n-(∑ i∈U, d i) : ℕ)-
            3*((Finset.univ\U).card : ℤ)))*
          PowerSeries.coeff (n-(∑ i∈U, d i))
            (∏ i∈Finset.univ\U, BoundaryGraph.boundarySeries P G (a i) (S.degree i) (physicalLengths S x i)))
      else 0 := by
  rw [actual_root_cusp_sum_raw_extracted P G S a d U hRoot n x hx]
  by_cases hN : (∑ i∈U, d i)≤n
  · rw [ite_eq_left hN,ite_eq_left hN,raw_finset_coeff]
  · rw [ite_eq_right hN,ite_eq_right hN]

end WP.V5.Stage1.RootedSkeleton
