import Papers.WP.Proof.Combinatorics.CompactCapRoot.Majorant

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.CompactCapRoot
open Set Filter WP.External WP.RandomGeometry
open WP.V5.Stage1.MovingRoot WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CapProductTails

/-- Actual cap truncation is removed with an internally produced summable
tail. The comparison value MOVES with both cap lengths and parent saddle;
neither has to converge and there is no desired-error premise. -/
theorem actual_weighted_sum_difference_tendsto_zero (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a d : ℝ) (ha : 0<a) (hd : d<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a d)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) (L0 : ℝ) (hL0 : 0≤L0)
    (Ls : ℕ → ∀ i, Fin (p i) → ℝ) (hL : ∀ j i t, Ls j i t∈Icc (0 : ℝ) L0)
    (Rs : ℕ → Fin c → ℝ) (hR : ∀ j i, Rs j i∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => (∑' k : ℕ, weightedTerm P G b p (Ls j) (gs j) (ns j) a0 c (Rs j) k) -
      capProductValue P G b p (Ls j) (primitiveSaddleX (gs j) (ns j))) atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨C,_hC,hcap⟩ := cap_product_real_majorant P G b p hp hp2 L0 hL0
  obtain ⟨D,_hD,N,hweighted⟩ := weighted_terms_majorant P G b p hp hp2 c hc a d ha hd L0 hL0
  have hmajor := (powerTail_summable (-3/2) (by norm_num)).mul_left (D+C)
  have hgood : ∀ᶠ j in atTop, N≤gs j ∧ N≤ns j ∧ primitiveSaddleX (gs j) (ns j)∈Icc a d := by
    filter_upwards [hg.eventually_ge_atTop N,hn.eventually_ge_atTop N,hx] with j hgj hnj hxj
    exact ⟨hgj,hnj,hxj⟩
  have ht := tendsto_tsum_of_dominated_convergence hmajor
    (weighted_term_difference_tendsto_zero P G b p hp hp2 gs ns hg hn a d ha hd hx a0 c hc L0 hL0 Ls hL Rs hR) (by
      filter_upwards [hgood] with j hj
      intro k
      have hw := hweighted (gs j) (ns j) hj.1 hj.2.1 hj.2.2 (Ls j) (hL j) (Rs j) (hR j) a0 k
      have hcp := hcap (Ls j) (hL j) _ ⟨ha.le.trans hj.2.2.1,hj.2.2.2.trans hd.le⟩ k
      calc
        ‖weightedTerm P G b p (Ls j) (gs j) (ns j) a0 c (Rs j) k -
            PowerSeries.coeff k (capProductSeries P G b p (Ls j))*primitiveSaddleX (gs j) (ns j)^k‖
            ≤ ‖weightedTerm P G b p (Ls j) (gs j) (ns j) a0 c (Rs j) k‖ +
              ‖PowerSeries.coeff k (capProductSeries P G b p (Ls j))*primitiveSaddleX (gs j) (ns j)^k‖ := norm_sub_le _ _
        _ = weightedTerm P G b p (Ls j) (gs j) (ns j) a0 c (Rs j) k +
              PowerSeries.coeff k (capProductSeries P G b p (Ls j))*primitiveSaddleX (gs j) (ns j)^k := by
          rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hw.1,abs_of_nonneg hcp.1]
        _ ≤ D*powerTail (-3/2) k+C*powerTail (-3/2) k := add_le_add hw.2 hcp.2
        _ = (D+C)*powerTail (-3/2) k := by ring)
  simp only [tsum_zero] at ht
  apply ht.congr'
  filter_upwards [hgood] with j hj
  have hws : Summable (fun k => weightedTerm P G b p (Ls j) (gs j) (ns j) a0 c (Rs j) k) := by
    apply Summable.of_norm_bounded ((powerTail_summable (-3/2) (by norm_num)).mul_left D)
    intro k
    have hw := hweighted (gs j) (ns j) hj.1 hj.2.1 hj.2.2 (Ls j) (hL j) (Rs j) (hR j) a0 k
    simpa only [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2
  have hcp := cap_product_hasSum P G b p hp hp2 L0 hL0 (Ls j) (hL j) _
    ⟨ha.le.trans hj.2.2.1,hj.2.2.2.trans hd.le⟩
  rw [hws.tsum_sub hcp.summable,hcp.tsum_eq]

end WP.V5.Stage1.CompactCapRoot
