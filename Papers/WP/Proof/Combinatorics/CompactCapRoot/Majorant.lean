import Papers.WP.Proof.Coefficients.V5CompactCapRoot.Terms
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.CompactCapRoot
open Set Filter WP.External WP.RandomGeometry
open WP.V5.Stage1.MovingRoot WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.CapProductTails

/-- The actual cap/root convolution has a single summable majorant on the
full joint length box and parent compact interval, for ALL inherited and
cap indices. This bound is produced internally from the actual series. -/
theorem weighted_terms_majorant (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (c : ℕ) (hc : c=1 ∨ c=2) (a d : ℝ) (ha : 0<a) (hd : d<xCritical)
    (L0 : ℝ) (hL0 : 0≤L0) :
    ∃ D : ℝ, 0<D ∧ ∃ N : ℕ, ∀ g n : ℕ, N≤g → N≤n → primitiveSaddleX g n∈Icc a d →
      ∀ L : ∀ i, Fin (p i) → ℝ, (∀ i t, L i t∈Icc (0 : ℝ) L0) →
      ∀ R : Fin c → ℝ, (∀ i, R i∈Icc (0 : ℝ) L0) → ∀ a0 j : ℕ,
      0 ≤ weightedTerm P G b p L g n a0 c R j ∧
        weightedTerm P G b p L g n a0 c R j≤D*powerTail (-3/2) j := by
  obtain ⟨C,hC,hcap⟩ := cap_product_real_majorant P G b p hp hp2 L0 hL0
  obtain ⟨B,hB,N,hroot⟩ := root_terms_all_indices_bound P G c hc a d ha hd L0
  refine ⟨C*B,mul_pos hC hB,N,?_⟩
  intro g n hg hn hx L hL R hR a0 j
  have hx' : primitiveSaddleX g n∈Icc (0 : ℝ) xCritical := ⟨ha.le.trans hx.1,hx.2.trans hd.le⟩
  have hb := hcap L hL _ hx' j
  have hr := hroot g n hg hn hx R hR a0 j
  refine ⟨mul_nonneg hb.1 hr.1,?_⟩
  calc
    _ ≤ (C*powerTail (-3/2) j)*B := mul_le_mul hb.2 hr.2 hr.1 (hb.1.trans hb.2)
    _ = _ := by ring

/-- Fixed-term comparison with the MOVING cap value; neither the cap
lengths nor the parent saddle is required to converge. -/
theorem weighted_term_difference_tendsto_zero (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a d : ℝ) (ha : 0<a) (hd : d<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a d)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) (L0 : ℝ) (hL0 : 0≤L0)
    (Ls : ℕ → ∀ i, Fin (p i) → ℝ) (hL : ∀ j i t, Ls j i t∈Icc (0 : ℝ) L0)
    (Rs : ℕ → Fin c → ℝ) (hR : ∀ j i, Rs j i∈Icc (0 : ℝ) L0) (k : ℕ) :
    Tendsto (fun j => weightedTerm P G b p (Ls j) (gs j) (ns j) a0 c (Rs j) k -
      PowerSeries.coeff k (capProductSeries P G b p (Ls j))*primitiveSaddleX (gs j) (ns j)^k)
      atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨C,_hC,hcap⟩ := cap_product_real_majorant P G b p hp hp2 L0 hL0
  have hroot := (root_term_tendsto_one P G gs ns hg hn a d ha hd hx a0 c hc L0 hL0 Rs hR k).sub_const 1
  simp only [sub_self] at hroot
  have hbound : ∀ᶠ j in atTop,
      |PowerSeries.coeff k (capProductSeries P G b p (Ls j))*primitiveSaddleX (gs j) (ns j)^k|≤C*powerTail (-3/2) k := by
    filter_upwards [hx] with j hxj
    have hh := hcap (Ls j) (hL j) _ ⟨ha.le.trans hxj.1,hxj.2.trans hd.le⟩ k
    simpa only [abs_of_nonneg hh.1] using hh.2
  have ht := bdd_le_mul_tendsto_zero' (C*powerTail (-3/2) k) hbound hroot
  apply ht.congr'
  exact Eventually.of_forall (fun j => by unfold weightedTerm;ring)

end WP.V5.Stage1.CompactCapRoot
