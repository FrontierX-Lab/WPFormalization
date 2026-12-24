import Papers.WP.Proof.Coefficients.V5CompactCapRoot.Cauchy
import Papers.WP.Proof.Combinatorics.CompactCapRoot.Dominated

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.CompactCapRoot
open Set Filter WP.External WP.RandomGeometry
open WP.V5.Stage1.MovingRoot WP.V5.Stage1.ActualBoundaryGraph

/-- Actual bounded-boundary cap/root factorization with arbitrary moving
physical cap/root lengths and a parent saddle anywhere in the complete
compact interval. The full signed extraction and all labels are literal. -/
theorem actual_compact_cap_root_factorization (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a d : ℝ) (ha : 0<a) (hd : d<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a d)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) (L0 : ℝ) (hL0 : 0≤L0)
    (Ls : ℕ → ∀ i, Fin (p i) → ℝ) (hL : ∀ j i t, Ls j i t∈Icc (0 : ℝ) L0)
    (Rs : ℕ → Fin c → ℝ) (hR : ∀ j i, Rs j i∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => normalizedCapRoot P G b p (Ls j) (gs j) (ns j) a0 c (Rs j) -
      capProductValue P G b p (Ls j) (primitiveSaddleX (gs j) (ns j))) atTop (𝓝 (0 : ℝ)) := by
  apply (actual_weighted_sum_difference_tendsto_zero P G b p hp hp2 gs ns hg hn a d ha hd hx
    a0 c hc L0 hL0 Ls hL Rs hR).congr'
  filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 2] with j hgj hnj
  rw [normalized_cap_root_tsum_identity P G b p (Ls j) (gs j) (ns j) a0 c (Rs j) hgj hnj]

/-- ONE threshold precedes ALL g,n, both complete physical length boxes
and the entire compact parent interval. No supplied coefficient bound,
sup-finiteness or convolution limit is a premise. -/
theorem actual_compact_cap_root_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) (a d : ℝ) (ha : 0<a) (hd : d<xCritical)
    (L0 : ℝ) (hL0 : 0≤L0) (ε : ℝ) (hε : 0<ε) :
    ∃ M : ℕ, ∀ g n : ℕ, M≤g → M≤n → primitiveSaddleX g n∈Icc a d →
      ∀ L : ∀ i, Fin (p i) → ℝ, (∀ i t, L i t∈Icc (0 : ℝ) L0) →
      ∀ R : Fin c → ℝ, (∀ i, R i∈Icc (0 : ℝ) L0) →
        |normalizedCapRoot P G b p L g n a0 c R-capProductValue P G b p L (primitiveSaddleX g n)|≤ε := by
  by_contra hbad
  push Not at hbad
  have hchoose (j : ℕ) : ∃ g n : ℕ, ∃ L : ∀ i, Fin (p i) → ℝ, ∃ R : Fin c → ℝ,
      j+2≤g ∧ j+2≤n ∧ primitiveSaddleX g n∈Icc a d ∧
      (∀ i t, L i t∈Icc (0 : ℝ) L0) ∧ (∀ i, R i∈Icc (0 : ℝ) L0) ∧
        ε < |normalizedCapRoot P G b p L g n a0 c R-capProductValue P G b p L (primitiveSaddleX g n)| := by
    obtain ⟨g,n,hg,hn,hx,L,hL,R,hR,herr⟩ := hbad (j+2)
    exact ⟨g,n,L,R,hg,hn,hx,hL,hR,herr⟩
  choose gs ns Ls Rs hgs hns hxs hLs hRs herr using hchoose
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
  have ht := actual_compact_cap_root_factorization P G b p hp hp2 gs ns hg hn a d ha hd
    (Eventually.of_forall hxs) a0 c hc L0 hL0 Ls hLs Rs hRs
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  have hclose : |normalizedCapRoot P G b p (Ls j) (gs j) (ns j) a0 c (Rs j) -
      capProductValue P G b p (Ls j) (primitiveSaddleX (gs j) (ns j))|<ε := by
    simpa only [Real.dist_eq,sub_zero] using hj
  exact (not_lt_of_ge hclose.le) (herr j)

/-- The SAME genuine uniform result in the original positive minimum-size
budget, with no restriction on the relative rates of g and n beyond the
explicit parent compact interval. -/
theorem actual_compact_cap_root_size_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) (a d : ℝ) (ha : 0<a) (hd : d<xCritical)
    (L0 : ℝ) (hL0 : 0≤L0) (ε : ℝ) (hε : 0<ε) :
    ∃ M : ℝ, 0<M ∧ ∀ g n : ℕ,
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → primitiveSaddleX g n∈Icc a d →
      ∀ L : ∀ i, Fin (p i) → ℝ, (∀ i t, L i t∈Icc (0 : ℝ) L0) →
      ∀ R : Fin c → ℝ, (∀ i, R i∈Icc (0 : ℝ) L0) →
        |normalizedCapRoot P G b p L g n a0 c R-capProductValue P G b p L (primitiveSaddleX g n)|≤ε := by
  obtain ⟨N,hbound⟩ := actual_compact_cap_root_uniform P G b p hp hp2 a0 c hc a d ha hd L0 hL0 ε hε
  refine ⟨2*(N : ℝ)+2,by positivity,?_⟩
  intro g n hsize hx L hL R hR
  have hgR : (N : ℝ)≤g := by
    have hh := hsize.trans (min_le_left _ _)
    linarith
  have hnR : (N : ℝ)≤((n-1 : ℕ) : ℝ) := by
    have hh := hsize.trans (min_le_right _ _)
    have : (0 : ℝ)≤N := Nat.cast_nonneg _
    linarith
  have hgN : N≤g := by exact_mod_cast hgR
  have hnN : N≤n-1 := by exact_mod_cast hnR
  exact hbound g n hgN (by omega) hx L hL R hR

end WP.V5.Stage1.CompactCapRoot
