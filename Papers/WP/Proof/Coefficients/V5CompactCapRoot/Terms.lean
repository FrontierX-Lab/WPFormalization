import Papers.WP.Proof.Coefficients.V5CompactCapRoot.AllIndices
import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.CapValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.CompactCapRoot
open Set Filter WP.External WP.RandomGeometry
open WP.V5.Stage1.MovingRoot WP.V5.Stage1.ActualBoundaryGraph

/-- Actual normalized bounded root after cap degree j. The ORIGINAL support
is a0+j<=n; impossible negative extraction indices contribute zero, including
the complete a0>n prefix. No truncation is reinterpreted as a negative index. -/
def rootTerm (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n a0 c : ℕ) (R : Fin c → ℝ) (j : ℕ) : ℝ :=
  if a0+j≤n then normalizedMovingRoot P G g n (a0+j) c R else 0

/-- Literal actual cap coefficient times the common parent x^j and root
term. Both boundary families are the SAME G and have their original labels. -/
def weightedTerm (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (g n a0 c : ℕ) (R : Fin c → ℝ) (j : ℕ) : ℝ :=
  PowerSeries.coeff j (capProductSeries P G b p L)*primitiveSaddleX g n^j*rootTerm P G g n a0 c R j

/-- ONE internally produced bound for ALL cap/inherited indices, all root
lengths in the whole box, and all large g,n on the full compact interval. -/
theorem root_terms_all_indices_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (c : ℕ) (hc : c=1 ∨ c=2) (a b : ℝ) (ha : 0<a) (hb : b<xCritical) (L0 : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∃ N : ℕ, ∀ g n : ℕ, N≤g → N≤n → primitiveSaddleX g n∈Icc a b →
      ∀ R : Fin c → ℝ, (∀ i, R i∈Icc (0 : ℝ) L0) → ∀ a0 j : ℕ,
        0 ≤ rootTerm P G g n a0 c R j ∧ rootTerm P G g n a0 c R j≤D := by
  have hc1 : 1≤c := by omega
  obtain ⟨B,hB,hbox⟩ := moving_root_ratio_box_bound P G c hc1 L0
  obtain ⟨N,hnum⟩ := numerical_root_all_indices_bound P c hc a b ha hb
  refine ⟨B*3,mul_pos hB (by norm_num),N+1,?_⟩
  intro g n hg hn hx R hR a0 j
  have hg1 : 1≤g := by omega
  unfold rootTerm
  split_ifs with hs
  · rw [normalized_moving_root_factor P G g n (a0+j) c hc1 hg1 R]
    have hbc := hbox g n hg1 R hR (n-(a0+j))
    have hncoef := hnum g n (by omega) (by omega) hx (a0+j) hs
    exact ⟨mul_nonneg hbc.1 hncoef.1,mul_le_mul hbc.2 hncoef.2 hncoef.1 hB.le⟩
  · exact ⟨le_rfl,by positivity⟩

/-- At EACH fixed cap degree the literal actual root term tends to one,
with arbitrary varying root lengths, no extra geometric/marking hypothesis. -/
theorem root_term_tendsto_one (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a b)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) (L0 : ℝ) (hL0 : 0≤L0)
    (Rs : ℕ → Fin c → ℝ) (hR : ∀ j i, Rs j i∈Icc (0 : ℝ) L0) (k : ℕ) :
    Tendsto (fun j => rootTerm P G (gs j) (ns j) a0 c (Rs j) k) atTop (𝓝 (1 : ℝ)) := by
  apply (normalized_moving_root_tendsto_one P G gs ns hg hn a b ha hb hx (a0+k) c hc L0 hL0 Rs hR).congr'
  filter_upwards [hn.eventually_ge_atTop (a0+k)] with j hj
  rw [rootTerm,ite_eq_left hj]

end WP.V5.Stage1.CompactCapRoot
