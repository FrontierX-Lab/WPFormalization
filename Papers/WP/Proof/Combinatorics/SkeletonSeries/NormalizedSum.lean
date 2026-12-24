import Papers.WP.Proof.Combinatorics.SkeletonSeries.Normalization

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.SkeletonSeries
open WP.External WP.Critical

/-- COMPLETE actual original cusp-label WP kernel sum, with the exact
source P=(2*pi^2) dimension exponent and j! exponential convention.
All individual labels/empty fibres remain, and all unstable terms vanish
in the defined series. No Gamma majorant or abstract expected law is used. -/
theorem actual_wp_cusp_label_sum_normalized
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (a : Fin q → ℕ) (n : ℕ) (x : Fin r → ℝ)
    (hx : ∀ e, 0 ≤ x e) :
    (∑ sigma : Fin n → Fin q,
      if (∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)) then
        (S.cutData a sigma).volumeProduct G x else 0)=
      (n.factorial : ℝ)*(2*Real.pi^2)^((3*(∑ i, (a i : ℤ))+2*(r : ℤ)+(n : ℤ)-3*(q : ℤ)))*
        PowerSeries.coeff n (∏ i, BoundaryGraph.boundarySeries P G (a i) (S.degree i) (physicalLengths S x i)) := by
  rw [actual_wp_cusp_label_sum P G S a n x hx,raw_product_coeff]
  have hd : (∑ i : Fin q, (S.degree i : ℤ))=2*(r : ℤ) := by exact_mod_cast S.sum_degree
  rw [hd]
  ring

end WP.V5.Stage1.SkeletonSeries
