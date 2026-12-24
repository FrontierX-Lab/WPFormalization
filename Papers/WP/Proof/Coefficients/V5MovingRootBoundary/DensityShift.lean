import Papers.WP.Proof.Marked.ExternalBoundaryDensityContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
namespace WP.V5.Stage1.MovingRoot
open Set Filter

/-- A fixed original cusp/marking shift changes the actual densityY
parameter by o(1), uniformly even at unbounded n/g. The source global
weighted inverse bound is proved and no density-continuity field is assumed. -/
theorem fixed_densityY_shift (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop) (q c : ℕ) :
    Tendsto (fun j => densityY (((c+(ns j-q) : ℕ) : ℝ)/(gs j : ℝ))-
      densityY ((ns j : ℝ)/(gs j : ℝ))) atTop (𝓝 (0 : ℝ)) := by
  let C : ℝ := (Real.pi^2/2)*|(c : ℝ)-(q : ℝ)|
  have hgr : Tendsto (fun j => (gs j : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hg
  have hlim : Tendsto (fun j => C/(gs j : ℝ)) atTop (𝓝 (0 : ℝ)) := hgr.const_div_atTop C
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop q] with j hgj hnj
  have hgpos : (0 : ℝ)<gs j := by exact_mod_cast (show 0<gs j by omega)
  let a : ℝ := ((c+(ns j-q) : ℕ) : ℝ)/(gs j : ℝ)
  let b : ℝ := (ns j : ℝ)/(gs j : ℝ)
  have ha : 0≤a := by dsimp only [a];positivity
  have hb : 0≤b := by dsimp only [b];positivity
  have hd : a-b=((c : ℝ)-(q : ℝ))/(gs j : ℝ) := by
    dsimp only [a,b]
    rw [Nat.cast_add,Nat.cast_sub hnj]
    ring
  have hY := Analysis.volume_profile_densityY_weighted_difference a b ha hb
  have hden : 1≤1+min a b := by have hm:=le_min ha hb;linarith
  rw [Real.norm_eq_abs]
  change |densityY a-densityY b|≤C/(gs j : ℝ)
  calc
    _ ≤ (Real.pi^2/2)*(|a-b|/(1+min a b)) := by simpa only [div_eq_mul_inv,mul_assoc] using hY
    _ ≤ (Real.pi^2/2)*|a-b| :=
      mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hden) (by positivity)
    _ = _ := by rw [hd,abs_div,abs_of_pos hgpos];dsimp only [C];ring

/-- Relative products of the actual Bessel boundary profile are stable
under a fixed cusp/mark shift for ARBITRARY varying physical lengths in the
full box. Neither n/g convergence nor a boundary-error field is a premise. -/
theorem fixed_boundary_profile_shift (p : ℕ) (L0 : ℝ)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (q c : ℕ) (Ls : ℕ → Fin p → ℝ) (hL : ∀ j i, Ls j i∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => (∏ i, boundaryFactor (densityY (((c+(ns j-q) : ℕ) : ℝ)/(gs j : ℝ))) (Ls j i))/
      (∏ i, boundaryFactor (densityY ((ns j : ℝ)/(gs j : ℝ))) (Ls j i))) atTop (𝓝 (1 : ℝ)) := by
  have hshift := fixed_densityY_shift gs ns hg hn q c
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := boundaryFactor_product_uniform_relative_continuity p L0 (ε/2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp hshift δ hδ] with j hj
  have ha : 0≤((c+(ns j-q) : ℕ) : ℝ)/(gs j : ℝ) := by positivity
  have hb : 0≤(ns j : ℝ)/(gs j : ℝ) := by positivity
  have hY := (Analysis.densityY_spec _ ha).1
  have hZ := (Analysis.densityY_spec _ hb).1
  have hd : |densityY (((c+(ns j-q) : ℕ) : ℝ)/(gs j : ℝ))-
      densityY ((ns j : ℝ)/(gs j : ℝ))|<δ := by simpa only [Real.dist_eq,sub_zero] using hj
  have ht := hclose _ ⟨hY.1,hY.2.le⟩ _ ⟨hZ.1,hZ.2.le⟩ (Ls j) (hL j) hd
  rw [Real.dist_eq]
  exact ht.trans_lt (half_lt_self hε)

end WP.V5.Stage1.MovingRoot
