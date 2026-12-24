import Papers.WP.Proof.Combinatorics.ParentBudget.Budget

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
namespace WP.V5.Stage1.ParentBudget
open Set Filter WP.RandomGeometry

/-- The source nonleading scale g^(c-1) is genuinely negligible relative
to n^c on an eventual compact parent interval, c=1/2. Both size comparisons
are produced from the literal parent saddle, not imposed as asymptotics. -/
theorem actual_compact_nonleading_scale (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a b)
    (c : ℕ) (hc : c=1 ∨ c=2) :
    Tendsto (fun j => (gs j : ℝ)^((c : ℤ)-1)/(ns j : ℝ)^c) atTop (𝓝 (0 : ℝ)) := by
  have hinv : Tendsto (fun j => (1 : ℝ)/(ns j : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_iff.mpr hn).const_div_atTop 1
  rcases hc with rfl|rfl
  · simpa only [Nat.cast_one,sub_self,zpow_zero,pow_one] using hinv
  · obtain ⟨d,N,hd,_hN,hbudget⟩ := compact_parent_density_budget a b ha hb
    have hbound : ∀ᶠ j in atTop, |(gs j : ℝ)/(ns j : ℝ)|≤1/d := by
      filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 2,hx] with j hgj hnj hxj
      have hng : 0<(ns j : ℝ) := by exact_mod_cast (show 0<ns j by omega)
      have hh := (hbudget (gs j) (ns j) hgj hnj hxj).1
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hng.le)]
      apply (div_le_iff₀ hng).mpr
      calc
        _ ≤ (ns j : ℝ)/d := (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hh)
        _ = (1/d)*(ns j : ℝ) := by ring
    have ht := bdd_le_mul_tendsto_zero' (1/d) hbound hinv
    apply ht.congr'
    exact Eventually.of_forall (fun j => by norm_num only [Nat.cast_ofNat,Int.reduceSub,zpow_one];ring)

end WP.V5.Stage1.ParentBudget
