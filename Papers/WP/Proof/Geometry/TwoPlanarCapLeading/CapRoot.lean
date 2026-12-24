import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Majorant
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.CompactCapRoot WP.V5.Stage1.MovingRoot

/-- The genuine two-cap, twice-marked-root convolution factorizes with
ALL cap coefficients retained. A summable convolution of proved planar
endpoint majorants supplies domination, with no asymptotic input field. -/
theorem two_cap_root_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a b : ℝ) (ha : 0< a) (hb : b< xCritical)
    (hx : ∀ᶠ j in atTop,primitiveSaddleX (gs j) (ns j)∈Icc a b)
    (x0 : ℝ) (hx0 : x0∈Icc (0 : ℝ) xCritical)
    (hparent : Tendsto (fun j => primitiveSaddleX (gs j) (ns j)) atTop (𝓝 x0))
    (L0 : ℝ) (hL0 : 0≤ L0) (Ls : ℕ→Fin 2→ℝ) (hL : ∀j i,Ls j i∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => normalizedCapRoot P G 2 (fun _ => 1) (fun i _ => Ls j i)
      (gs j) (ns j) 0 2 (Ls j)-
        capProductValue P G 2 (fun _ => 1) (fun i _ => Ls j i) x0) atTop (𝓝 (0 : ℝ)) := by
  let W (j k : ℕ) := weightedTerm P G 2 (fun _ => 1) (fun i _ => Ls j i)
    (gs j) (ns j) 0 2 (Ls j) k
  let C (j k : ℕ) := PowerSeries.coeff k (capSeries P G (Ls j))*x0^k
  have hMs := two_cap_majorant_summable P L0
  have hpoint (k : ℕ) : Tendsto (fun j => W j k-C j k) atTop (𝓝 (0 : ℝ)) := by
    have hcoef : ∀ᶠ j in atTop,
        |PowerSeries.coeff k (capSeries P G (Ls j))|≤ twoCapMajorant P L0 k/xCritical^k := by
      apply Eventually.of_forall
      intro j
      have h := two_cap_term_bound P G L0 (Ls j) (hL j) xCritical
        ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩ k
      have hp := pow_pos Analysis.xCritical_pos_parameter k
      rw [abs_of_nonneg (nonneg_of_mul_nonneg_left h.1 hp)]
      exact (le_div_iff₀ hp).mpr h.2
    have hr := root_term_tendsto_one P G gs ns hg hn a b ha hb hx
      0 2 (Or.inr rfl) L0 hL0 Ls hL k
    have ht0 := ((hparent.pow k).mul hr).sub_const (x0^k)
    simp only [mul_one,sub_self] at ht0
    have ht := bdd_le_mul_tendsto_zero' _ hcoef ht0
    apply ht.congr
    intro j
    dsimp only [W,C,weightedTerm]
    rw [←capSeries_eq_product]
    ring
  obtain ⟨D,hD,N,hroot⟩ := root_terms_all_indices_bound P G 2 (Or.inr rfl) a b ha hb L0
  have hgood : ∀ᶠ j in atTop,N≤ gs j ∧ N≤ ns j ∧
      primitiveSaddleX (gs j) (ns j)∈Icc a b := by
    filter_upwards [hg.eventually_ge_atTop N,hn.eventually_ge_atTop N,hx] with j hgj hnj hxj
    exact ⟨hgj,hnj,hxj⟩
  have hWbound (j : ℕ) (hj : N≤ gs j ∧ N≤ ns j ∧ primitiveSaddleX (gs j) (ns j)∈Icc a b)
      (k : ℕ) : 0≤ W j k ∧ W j k≤ D*twoCapMajorant P L0 k := by
    have hr := hroot (gs j) (ns j) hj.1 hj.2.1 hj.2.2 (Ls j) (hL j) 0 k
    have hc := two_cap_term_bound P G L0 (Ls j) (hL j) (primitiveSaddleX (gs j) (ns j))
      ⟨ha.le.trans hj.2.2.1,hj.2.2.2.trans hb.le⟩ k
    dsimp only [W,weightedTerm]
    rw [←capSeries_eq_product]
    refine ⟨mul_nonneg hc.1 hr.1,?_⟩
    calc
      _ ≤ twoCapMajorant P L0 k*D := mul_le_mul hc.2 hr.2 hr.1
        (le_trans hc.1 hc.2)
      _ = _ := by ring
  have ht := tendsto_tsum_of_dominated_convergence (hMs.mul_left (D+1)) hpoint (by
    filter_upwards [hgood] with j hj
    intro k
    have hw := hWbound j hj k
    have hc := two_cap_term_bound P G L0 (Ls j) (hL j) x0 hx0 k
    calc
      ‖W j k-C j k‖≤‖W j k‖+‖C j k‖ := norm_sub_le _ _
      _ = W j k+C j k := by rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hw.1,abs_of_nonneg hc.1]
      _ ≤ D*twoCapMajorant P L0 k+twoCapMajorant P L0 k := add_le_add hw.2 hc.2
      _ = (D+1)*twoCapMajorant P L0 k := by ring)
  simp only [tsum_zero] at ht
  apply ht.congr'
  filter_upwards [hgood,hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 2] with j hj hgj hnj
  have hWs : Summable (W j) := by
    apply Summable.of_norm_bounded (hMs.mul_left D)
    intro k
    have hh := hWbound j hj k
    simpa only [Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2
  have hCs : Summable (C j) := Summable.of_nonneg_of_le
    (fun k => (two_cap_term_bound P G L0 (Ls j) (hL j) x0 hx0 k).1)
    (fun k => (two_cap_term_bound P G L0 (Ls j) (hL j) x0 hx0 k).2) hMs
  rw [hWs.tsum_sub hCs,
    normalized_cap_root_tsum_identity P G 2 (fun _ => 1) (fun i _ => Ls j i)
      (gs j) (ns j) 0 2 (Ls j) hgj hnj]
  simp only [W,C,capProductValue,capProductSeries,Fin.prod_univ_two,capSeries]

end WP.V5.Stage1.TwoPlanarCaps
