import Papers.WP.Proof.Combinatorics.RootedSkeleton.Dimensions
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LiteralIdentification
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedSkeleton
open WP.External WP.Critical WP.Task2.CoefficientsWindows WP.V5.Stage1.SkeletonSeries

/-- The COMPLETE inherited-cusp constrained actual WP sum divided by its
SAME-G parent volume has the exact source n P^(-r)/product a0! prefactor,
normalized actual root volumes and outside-series coefficient ratio.
Every input is ordinary finite cut/Euler/stability data, never a result field. -/
theorem actual_root_cusp_parent_ratio
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (a d : Fin q → ℕ) (U : Finset (Fin q))
    (g n : ℕ) (hn : 1 ≤ n) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (a i) (S.degree i+d i))
    (hEuler : (∑ i, a i)+r+1=g+q) (hN : (∑ i∈U, d i)≤n)
    (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (∑ sigma : Fin n → Fin q,
      if ((∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)) ∧
        (∀ i∈U, cutCuspHistogram sigma i=d i)) then (S.cutData a sigma).volumeProduct G x else 0)/cuspVolume G g n=
      ((n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*
      (∏ i∈U, wpVolume G (a i) (S.degree i+d i)
        (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i))/
          (2*Real.pi^2)^(dimension (a i) (S.degree i+d i)))*
      (PowerSeries.coeff (n-(∑ i∈U, d i))
        (∏ i∈Finset.univ\U, BoundaryGraph.boundarySeries P G (a i) (S.degree i) (physicalLengths S x i))/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  let B : ℝ := 2*Real.pi^2
  let po : ℝ := B^(outsideExponent S a d U n)
  let pc : ℝ := ∏ i∈U, B^(dimension (a i) (S.degree i+d i))
  let pp : ℝ := B^(dimension g n)
  let cf : ℝ := ∏ i∈U, ((d i).factorial : ℝ)
  let vol : ℝ := ∏ i∈U, wpVolume G (a i) (S.degree i+d i)
    (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i))
  let coef : ℝ := PowerSeries.coeff (n-(∑ i∈U, d i))
    (∏ i∈Finset.univ\U, BoundaryGraph.boundarySeries P G (a i) (S.degree i) (physicalLengths S x i))
  have hB : B≠0 := by dsimp only [B];positivity
  have hpc : pc≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hB)
  have hpp : pp≠0 := pow_ne_zero _ hB
  have hcf : cf≠0 := by dsimp only [cf];positivity
  have hnf : ((n-1).factorial : ℝ)≠0 := by positivity
  have hcv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn
  have hpow : po*pc=pp*B^(-(r : ℤ)) := rooted_power_balance S a d U g n hParent hRoot hEuler hN
  have hfac : (n.factorial : ℝ)=(n : ℝ)*((n-1).factorial : ℝ) := by
    have he : n=n-1+1 := by omega
    conv_lhs => rw [he,Nat.factorial_succ]
    rw [Nat.cast_mul]
    congr 1
    exact_mod_cast he.symm
  rw [actual_root_cusp_sum_normalized P G S a d U hRoot n x hx,ite_eq_left hN,
    BoundaryGraph.parent_coefficient_geometric P G g n hn hParent,Finset.prod_div_distrib]
  change ((n.factorial : ℝ)/cf)*vol*(po*coef)/cuspVolume G g n=
    ((n : ℝ)*B^(-(r : ℤ))/cf)*(vol/pc)*(coef/(cuspVolume G g n/(pp*((n-1).factorial : ℝ))))
  rw [hfac]
  field_simp [hcf,hnf,hcv.ne',hpp,hpc]
  linear_combination vol*coef*hpow

end WP.V5.Stage1.RootedSkeleton
