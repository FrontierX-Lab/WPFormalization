import Papers.WP.Proof.Coefficients.V5MovingRootBoundary.Coefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.MovingRoot
open Set Filter WP.External WP.RandomGeometry

/-- The ACTUAL same-G bounded root equivalent is uniform on the ENTIRE
joint parent compact interval and physical length box, with one threshold
before ALL g,n,L. No supplied geometric/variance/error bound is a premise. -/
theorem normalized_moving_root_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) (a b : ℝ) (ha : 0<a) (hb : b<xCritical)
    (L0 : ℝ) (hL0 : 0≤L0) (ε : ℝ) (hε : 0<ε) :
    ∃ M : ℕ, ∀ g n : ℕ, M≤g → M≤n → primitiveSaddleX g n∈Icc a b →
      ∀ L : Fin c → ℝ, (∀ i, L i∈Icc (0 : ℝ) L0) →
        |normalizedMovingRoot P G g n a0 c L-1|≤ε := by
  by_contra hbad
  push Not at hbad
  have hchoose (j : ℕ) : ∃ g n : ℕ, ∃ L : Fin c → ℝ,
      j+2≤g ∧ j+2≤n ∧ primitiveSaddleX g n∈Icc a b ∧
      (∀ i, L i∈Icc (0 : ℝ) L0) ∧ ε < |normalizedMovingRoot P G g n a0 c L-1| := by
    obtain ⟨g,n,hg,hn,hx,L,hL,herr⟩ := hbad (j+2)
    exact ⟨g,n,L,hg,hn,hx,hL,herr⟩
  choose gs ns Ls hgs hns hxs hLs herr using hchoose
  have hg : Tendsto gs atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop d] with j hj
    have := hgs j
    omega
  have hn : Tendsto ns atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop d] with j hj
    have := hns j
    omega
  have ht := normalized_moving_root_tendsto_one P G gs ns hg hn a b ha hb (Eventually.of_forall hxs)
    a0 c hc L0 hL0 Ls hLs
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  have hclose : |normalizedMovingRoot P G (gs j) (ns j) a0 c (Ls j)-1|<ε := by
    simpa only [Real.dist_eq] using hj
  exact (not_lt_of_ge hclose.le) (herr j)

end WP.V5.Stage1.MovingRoot
