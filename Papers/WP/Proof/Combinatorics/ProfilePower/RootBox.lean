import Papers.WP.Proof.Combinatorics.ProfilePower.Budget

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.ProfilePower
open Set WP.External WP.Task2.CoefficientsWindows WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.CarrierBox
variable {r q : ℕ}

/-- Explicit fixed-root product of actual cusp volumes and exponential box
budgets; no supplied supremum/positivity input or reindexed root model. -/
def rootBoxConstant (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ) (L0 : ℝ) : ℝ :=
  ∏ i∈U, (Real.exp (((S.degree i+d i : ℕ) : ℝ)*L0/2)*cuspVolume G (h i) (S.degree i+d i))/
    (2*Real.pi^2)^(dimension (h i) (S.degree i+d i))

lemma rootBoxConstant_nonneg (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ) (L0 : ℝ) :
    0≤rootBoxConstant P G S U h d L0 := by
  unfold rootBoxConstant cuspVolume wpVolume
  positivity

/-- Bound every ORIGINAL selected actual WP volume factor on the entire
physical edge box. The closed/empty cases use the existing absolute volume
bound, without any new positivity or kappa classic. -/
theorem actual_rootVolumeProduct_box
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (hL0 : 0≤L0) (x : Fin r → ℝ) (hx : ∀ e, x e∈Icc (0 : ℝ) L0) :
    0≤rootVolumeProduct P G S U h d x ∧
      rootVolumeProduct P G S U h d x≤rootBoxConstant P G S U h d L0 := by
  have hb (i : Fin q) (hi : i∈U) := actual_volume_box_upper P G (h i) (S.degree i+d i) (hRoot i hi) L0
    (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i))
    (extended_lengths_mem_box _ _ L0 hL0 (fun j => hx _))
  unfold rootVolumeProduct rootBoxConstant
  refine ⟨Finset.prod_nonneg (fun i hi => div_nonneg (hb i hi).1 (by positivity)),?_⟩
  exact Finset.prod_le_prod₀ (fun i hi => div_nonneg (hb i hi).1 (by positivity))
    (fun i hi => div_le_div_of_nonneg_right (hb i hi).2 (by positivity))

end WP.V5.Stage1.ProfilePower
