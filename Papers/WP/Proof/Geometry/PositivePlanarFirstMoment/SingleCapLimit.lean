import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.SingleCap
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.PositivePlanar
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.CompactCapRoot WP.V5.Stage1.MovingRoot

/-- Direct degree-one cap factorization from the already proved summable
planar endpoint majorant and the actual root coefficient bounds. This
avoids the generic mixed-cap asymptotic route and its Manin--Zograf input. -/
theorem single_cap_root_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a b : ℝ) (ha : 0< a) (hb : b< xCritical)
    (hx : ∀ᶠ j in atTop,primitiveSaddleX (gs j) (ns j)∈Icc a b)
    (x0 : ℝ) (hx0 : x0∈Icc (0 : ℝ) xCritical)
    (hparent : Tendsto (fun j => primitiveSaddleX (gs j) (ns j)) atTop (𝓝 x0))
    (L0 : ℝ) (hL0 : 0≤ L0) (Ls : ℕ→ℝ) (hL : ∀j,Ls j∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => normalizedCapRoot P G 1 (fun _ => 1) (fun _ _ => Ls j)
      (gs j) (ns j) 0 1 (fun _ => Ls j)-
        capProductValue P G 1 (fun _ => 1) (fun _ _ => Ls j) x0) atTop (𝓝 (0 : ℝ)) := by
  let W (j k : ℕ) := weightedTerm P G 1 (fun _ => 1) (fun _ _ => Ls j)
    (gs j) (ns j) 0 1 (fun _ => Ls j) k
  let C (j k : ℕ) := boundaryCoefficient P G 0 1 (fun _ => Ls j) k*x0^k
  have hMs := single_cap_majorant_summable P L0
  have hpoint (k : ℕ) : Tendsto (fun j => W j k-C j k) atTop (𝓝 (0 : ℝ)) := by
    have hcoef : ∀ᶠ j in atTop,
        |boundaryCoefficient P G 0 1 (fun _ => Ls j) k|≤ singleCapMajorant P L0 k/xCritical^k := by
      apply Eventually.of_forall
      intro j
      have h := single_cap_term_bound P G L0 (Ls j) xCritical (hL j)
        ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩ k
      have hp := pow_pos Analysis.xCritical_pos_parameter k
      rw [abs_of_nonneg (nonneg_of_mul_nonneg_left h.1 hp)]
      exact (le_div_iff₀ hp).mpr h.2
    have hr := root_term_tendsto_one P G gs ns hg hn a b ha hb hx
      0 1 (Or.inl rfl) L0 hL0 (fun j _ => Ls j) (fun j _ => hL j) k
    have ht0 := ((hparent.pow k).mul hr).sub_const (x0^k)
    simp only [mul_one,sub_self] at ht0
    have ht := bdd_le_mul_tendsto_zero' _ hcoef ht0
    apply ht.congr
    intro j
    dsimp only [W,C,weightedTerm,capProductSeries]
    rw [Fin.prod_univ_one]
    simp only [boundarySeries,PowerSeries.coeff_mk]
    ring
  obtain ⟨D,hD,N,hroot⟩ := root_terms_all_indices_bound P G 1 (Or.inl rfl) a b ha hb L0
  have hgood : ∀ᶠ j in atTop,N≤ gs j ∧ N≤ ns j ∧
      primitiveSaddleX (gs j) (ns j)∈Icc a b := by
    filter_upwards [hg.eventually_ge_atTop N,hn.eventually_ge_atTop N,hx] with j hgj hnj hxj
    exact ⟨hgj,hnj,hxj⟩
  have hWbound (j : ℕ) (hj : N≤ gs j ∧ N≤ ns j ∧ primitiveSaddleX (gs j) (ns j)∈Icc a b)
      (k : ℕ) : 0≤ W j k ∧ W j k≤ D*singleCapMajorant P L0 k := by
    have hr := hroot (gs j) (ns j) hj.1 hj.2.1 hj.2.2 (fun _ => Ls j) (fun _ => hL j) 0 k
    have hc := single_cap_term_bound P G L0 (Ls j) (primitiveSaddleX (gs j) (ns j)) (hL j)
      ⟨ha.le.trans hj.2.2.1,hj.2.2.2.trans hb.le⟩ k
    dsimp only [W,weightedTerm,capProductSeries]
    rw [Fin.prod_univ_one]
    simp only [boundarySeries,PowerSeries.coeff_mk]
    refine ⟨mul_nonneg hc.1 hr.1,?_⟩
    calc
      _ ≤ singleCapMajorant P L0 k*D := mul_le_mul hc.2 hr.2 hr.1
        (le_trans hc.1 hc.2)
      _ = _ := by ring
  have ht := tendsto_tsum_of_dominated_convergence (hMs.mul_left (D+1)) hpoint (by
    filter_upwards [hgood] with j hj
    intro k
    have hw := hWbound j hj k
    have hc := single_cap_term_bound P G L0 (Ls j) x0 (hL j) hx0 k
    calc
      ‖W j k-C j k‖≤‖W j k‖+‖C j k‖ := norm_sub_le _ _
      _ = W j k+C j k := by rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hw.1,abs_of_nonneg hc.1]
      _ ≤ D*singleCapMajorant P L0 k+singleCapMajorant P L0 k := add_le_add hw.2 hc.2
      _ = (D+1)*singleCapMajorant P L0 k := by ring)
  simp only [tsum_zero] at ht
  apply ht.congr'
  filter_upwards [hgood,hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 2] with j hj hgj hnj
  have hWs : Summable (W j) := by
    apply Summable.of_norm_bounded (hMs.mul_left D)
    intro k
    have hh := hWbound j hj k
    simpa only [Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2
  have hCs : Summable (C j) := Summable.of_nonneg_of_le
    (fun k => (single_cap_term_bound P G L0 (Ls j) x0 (hL j) hx0 k).1)
    (fun k => (single_cap_term_bound P G L0 (Ls j) x0 (hL j) hx0 k).2) hMs
  rw [hWs.tsum_sub hCs,
    normalized_cap_root_tsum_identity P G 1 (fun _ => 1) (fun _ _ => Ls j)
      (gs j) (ns j) 0 1 (fun _ => Ls j) hgj hnj]
  dsimp only [W,C,capProductValue,capProductSeries]
  rw [Fin.prod_univ_one]
  simp only [boundarySeries,PowerSeries.coeff_mk]

end WP.V5.Stage1.PositivePlanar
