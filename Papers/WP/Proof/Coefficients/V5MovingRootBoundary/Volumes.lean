import Papers.WP.Proof.Coefficients.V5MovingRootBoundary.DensityShift
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.SingleMajorant
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.BoundedBoundaries

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.MovingRoot
open Set Filter WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient

def parentBoundaryProduct {c : ℕ} (g n : ℕ) (L : Fin c → ℝ) : ℝ :=
  ∏ i, boundaryFactor (densityY ((n : ℝ)/(g : ℝ))) (L i)

/-- Literal SAME-G bounded root boundary coefficient normalized by its
actual cusp coefficient and the computed PARENT n/g boundary profile. -/
def movingRootRatio (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n c : ℕ) (L : Fin c → ℝ) (k : ℕ) : ℝ :=
  boundaryCoefficient P G g c L k /
    (realCoeff (iteratedDeriv c (Phi P g)) k*parentBoundaryProduct g n L)

/-- Exact actual SAME-G volume ratio identity, before any limiting step.
The root uses the original extendBoundaryLengths convention. No surface/end
relabeling or decorated integration is inferred from this scalar identity. -/
theorem moving_root_ratio_exact (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n c : ℕ) (hc : 1 ≤ c) (hg : 1 ≤ g) (L : Fin c → ℝ) (k : ℕ) :
    movingRootRatio P G g n c L k=
      wpVolume G g (c+k) (extendBoundaryLengths (c+k) L)/
        (cuspVolume G g (c+k)*parentBoundaryProduct g n L) := by
  have hs : Stable g (c+k) := by unfold Stable;omega
  have hcv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g (c+k) hs (by omega)
  have hden : ((2*Real.pi^2)^(dimension g (c+k))*(k.factorial : ℝ))≠0 := by positivity
  have hB : parentBoundaryProduct g n L≠0 := (zero_lt_one.trans_le (one_le_boundaryFactor_product _ L)).ne'
  unfold movingRootRatio
  rw [boundaryCoefficient,ite_eq_left hs,cusp_coefficient_geometric P G g c k hs]
  field_simp [hcv.ne',hden,hB]

/-- An internally constructed common box bound for ALL indices, g and parent
n. No ratio/sup-finiteness bound or critical-profile field is assumed. -/
theorem moving_root_ratio_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (c : ℕ) (hc : 1 ≤ c) (L0 : ℝ) :
    ∃ B : ℝ, 0<B ∧ ∀ g n : ℕ, 1≤g → ∀ L : Fin c → ℝ,
      (∀ i, L i∈Icc (0 : ℝ) L0) → ∀ k : ℕ,
        0 ≤ movingRootRatio P G g n c L k ∧ movingRootRatio P G g n c L k≤B := by
  let B : ℝ := Real.exp ((c : ℝ)*L0/2)
  have hB : 0<B := Real.exp_pos _
  refine ⟨B,hB,?_⟩
  intro g n hg L hL k
  have hcoef := marked_coefficient_pos P g c k hc (by unfold Stable;omega)
  have hcb := boundary_coefficient_sandwich P G g c hc L (fun i => (hL i).1) k
  have hp : 1≤parentBoundaryProduct g n L := one_le_boundaryFactor_product _ L
  have hpp : 0<parentBoundaryProduct g n L := zero_lt_one.trans_le hp
  have hsum : (∑ i, L i)≤(c : ℝ)*L0 := by
    calc
      _ ≤ ∑ _i : Fin c, L0 := Finset.sum_le_sum (fun i _ => (hL i).2)
      _ = _ := by simp
  have hbudget : boundaryBudget L≤B := Real.exp_le_exp.mpr (by linarith)
  unfold movingRootRatio
  refine ⟨div_nonneg hcb.1 (mul_nonneg hcoef.le hpp.le),
    (div_le_iff₀ (mul_pos hcoef hpp)).mpr ?_⟩
  calc
    _ ≤ boundaryBudget L*realCoeff (iteratedDeriv c (Phi P g)) k := hcb.2.2
    _ ≤ B*realCoeff (iteratedDeriv c (Phi P g)) k := mul_le_mul_of_nonneg_right hbudget hcoef.le
    _ ≤ _ := by nlinarith [mul_nonneg (mul_pos hB hcoef).le (sub_nonneg.mpr hp)]

/-- ALL-density actual bounded-root profile transfer under a fixed original
cusp/marking shift. Physical lengths may vary arbitrarily in the full box;
no n/g limit, compactness, boundary replacement error or result field enters. -/
theorem moving_root_ratio_tendsto_one (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (q c : ℕ) (hc : 1 ≤ c) (L0 : ℝ) (hL0 : 0≤L0)
    (Ls : ℕ → Fin c → ℝ) (hL : ∀ j i, Ls j i∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => movingRootRatio P G (gs j) (ns j) c (Ls j) (ns j-q)) atTop (𝓝 (1 : ℝ)) := by
  let N : ℕ → ℕ := fun j => c+(ns j-q)
  have hvol : Tendsto (fun j => wpVolume G (gs j) (N j) (extendBoundaryLengths (N j) (Ls j))/
      (cuspVolume G (gs j) (N j)*∏ i, boundaryFactor (densityY ((N j : ℝ)/(gs j : ℝ))) (Ls j i))) atTop (𝓝 (1 : ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨g0,_,hbound⟩ := WP.V5.CoefficientsVolume.geometric_bounded_boundaries_proof P G c hc L0 hL0 (ε/2) (half_pos hε)
    filter_upwards [hg.eventually_ge_atTop g0] with j hj
    rw [Real.dist_eq]
    exact (hbound (gs j) hj (N j) (by dsimp only [N];omega) (Ls j) (hL j)).trans_lt (half_lt_self hε)
  have hprofile := fixed_boundary_profile_shift c L0 gs ns hg hn q c Ls hL
  have ht := hvol.mul hprofile
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 1] with j hgj
  rw [moving_root_ratio_exact P G (gs j) (ns j) c hc hgj (Ls j) (ns j-q)]
  have hs : Stable (gs j) (N j) := by unfold Stable;dsimp only [N];omega
  have hcv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G (gs j) (N j) hs (by dsimp only [N];omega)
  have hroot : (∏ i, boundaryFactor (densityY ((N j : ℝ)/(gs j : ℝ))) (Ls j i))≠0 :=
    (zero_lt_one.trans_le (one_le_boundaryFactor_product _ (Ls j))).ne'
  have hparent : parentBoundaryProduct (gs j) (ns j) (Ls j)≠0 :=
    (zero_lt_one.trans_le (one_le_boundaryFactor_product _ (Ls j))).ne'
  dsimp only [N,parentBoundaryProduct] at *
  field_simp [hcv.ne',hroot,hparent]

end WP.V5.Stage1.MovingRoot
