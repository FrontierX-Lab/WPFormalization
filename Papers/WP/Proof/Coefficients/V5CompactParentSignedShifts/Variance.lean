import Papers.WP.Proof.Analysis.VarianceCompactLower
import Papers.WP.Proof.Volumes.CuspLocalLimitAssembly
import Papers.WP.Proof.Volumes.MarkedGeneratingPositivity
import Papers.WP.Proof.Volumes.LeadingNormalization
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarPrefactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
namespace WP.V5.Stage1.CompactParent
open Set Filter WP.RandomGeometry

/-- The ACTUAL numerical model standard deviation diverges uniformly along
any compact-interior saddle sequence. The variance lower bound is produced
from the actual Euler Psi, not supplied as an own-result hypothesis. -/
theorem compact_sigma_tendsto_atTop (gs : ℕ → ℕ) (xs : ℕ → ℝ)
    (hg : Tendsto gs atTop atTop) (a b : ℝ) (ha : 0<a) (hb : b<xCritical)
    (hx : ∀ j, xs j∈Icc a b) :
    Tendsto (fun j => Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))) atTop atTop := by
  have hab : a≤b := (hx 0).1.trans (hx 0).2
  obtain ⟨v,hv,hbound⟩ := Analysis.compact_eulerPsi_positive_lower a b ha hab hb
  have hh := (Analysis.complexity_real_tendsto_atTop 1).comp hg
  have hbase := hh.atTop_mul_const hv
  have hvariance : Tendsto (fun j => (complexity (gs j) 1 : ℝ)*euler Psi (xs j)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hbase
    exact Eventually.of_forall (fun j => mul_le_mul_of_nonneg_left (hbound (xs j) (hx j)) (Nat.cast_nonneg _))
  exact Real.tendsto_sqrt_atTop.comp hvariance

/-- The literal integer signed shift has its genuine nonnegative index
and exact real displacement eventually; forward shifts are retained. -/
theorem signed_index_eventually (ms : ℕ → ℕ) (hm : Tendsto ms atTop atTop) (s : ℤ) :
    ∀ᶠ j in atTop, 0≤(ms j : ℤ)-s ∧
      (((((ms j : ℤ)-s).toNat : ℕ) : ℝ))=(ms j : ℝ)-(s : ℝ) := by
  filter_upwards [hm.eventually_ge_atTop s.toNat] with j hj
  have hindex : 0≤(ms j : ℤ)-s := by omega
  refine ⟨hindex,?_⟩
  have he := Int.toNat_of_nonneg hindex
  exact_mod_cast he

end WP.V5.Stage1.CompactParent
