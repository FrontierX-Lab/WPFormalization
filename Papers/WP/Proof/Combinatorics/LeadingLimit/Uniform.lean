import Papers.WP.Proof.Combinatorics.LeadingLimit.Complete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.LeadingLimit
open Set Filter WP.External WP.Critical
open WP.V5.Stage1.RootedGenus

/-- COMPLETE actual source kernel convergence is uniform on the entire
original physical edge box, not merely pointwise at fixed lengths. -/
theorem actual_complete_kernel_fixed_density_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) :
    TendstoUniformlyOn (fun j x => (jointKernel P G S U h d (gs j) (ns j) x/cuspVolume G (gs j) (ns j))/
      (ns j : ℝ)^U.card) (fixedModel P G S U h d lam) atTop {x | ∀ e, x e∈Icc (0 : ℝ) L0} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  rw [eventually_atTop]
  by_contra hbad
  push Not at hbad
  have hchoose (m : ℕ) : ∃ j : ℕ, ∃ x : Fin r → ℝ, m≤j ∧ (∀ e, x e∈Icc (0 : ℝ) L0) ∧
      ε≤dist ((jointKernel P G S U h d (gs j) (ns j) x/cuspVolume G (gs j) (ns j))/(ns j : ℝ)^U.card)
        (fixedModel P G S U h d lam x) := by
    obtain ⟨j,hj,x,hx,herr⟩ := hbad m
    exact ⟨j,x,hj,hx,by simpa only [dist_comm] using herr⟩
  choose js xs hjs hxs herr using hchoose
  have hJ : Tendsto js atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with j hj
    exact hj.trans (hjs j)
  have ht := actual_complete_kernel_fixed_density P G S hS U hc h d hRoot hCover
    (fun j => gs (js j)) (fun j => ns (js j)) (hg.comp hJ) lam hlam (hd.comp hJ) L0 hL0 xs hxs
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  have hclose : dist ((jointKernel P G S U h d (gs (js j)) (ns (js j)) (xs j)/
      cuspVolume G (gs (js j)) (ns (js j)))/(ns (js j) : ℝ)^U.card)
      (fixedModel P G S U h d lam (xs j))<ε := by
    simpa only [Real.dist_eq,sub_zero] using hj
  exact (not_lt_of_ge (herr j)) hclose

end WP.V5.Stage1.LeadingLimit
