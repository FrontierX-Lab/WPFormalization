import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
variable {M : Type*} [MetricSpace M]

/-- The original metric's maximal separated set, not a supplied net record.
We use separation r/2 and average on radius-r balls, so boundary points of
the closed covering balls also lie in the actual open averaging balls. -/
def netSet (r : ℝ≥0) : Set M := Metric.maximalSeparatedSet (r/2) univ

def netGraph (r : ℝ≥0) : SimpleGraph (netSet (M:=M) r) where
  Adj x y := x ≠ y ∧ dist x.val y.val < 3*(r:ℝ)
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, by simpa [dist_comm] using h.2⟩⟩
  loopless := ⟨by intro x h;exact h.1 rfl⟩

theorem packingNumber_ne_top [CompactSpace M] (r : ℝ≥0) (hr : 0<r) :
    Metric.packingNumber r (univ : Set M) ≠ ⊤ := by
  obtain ⟨N, _, hN, hcov⟩ := Metric.exists_finite_isCover_of_isCompact
    (ε:=r/2) (by positivity) (isCompact_univ : IsCompact (univ : Set M))
  have hext : Metric.externalCoveringNumber (r/2) (univ : Set M) ≤ N.encard :=
    iInf_le_of_le N (iInf_le _ hcov)
  have hp := Metric.packingNumber_two_mul_le_externalCoveringNumber (r/2) (univ : Set M)
  have heq : 2*(r/2)=r := by ring
  rw [heq] at hp
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hN) (hp.trans hext)

theorem netSet_finite [CompactSpace M] (r : ℝ≥0) (hr : 0<r) :
    (netSet (M:=M) r).Finite := by
  apply Set.encard_ne_top_iff.mp
  rw [netSet, Metric.encard_maximalSeparatedSet (packingNumber_ne_top (r/2) (by positivity))]
  exact packingNumber_ne_top (r/2) (by positivity)

theorem netSet_separated (r : ℝ≥0) : Metric.IsSeparated ((r/2 : ℝ≥0):ℝ≥0∞) (netSet (M:=M) r) :=
  Metric.isSeparated_maximalSeparatedSet

theorem netSet_cover [CompactSpace M] (r : ℝ≥0) (hr : 0<r) :
    Metric.IsCover (r/2) (univ : Set M) (netSet r) :=
  Metric.isCover_maximalSeparatedSet (packingNumber_ne_top (r/2) (by positivity))

theorem open_ball_cover [CompactSpace M] (r : ℝ≥0) (hr : 0<r) (x : M) :
    ∃ c : netSet (M:=M) r, x ∈ ball c.val (r:ℝ) := by
  obtain ⟨c, hc, hd⟩ := netSet_cover r hr (mem_univ x)
  refine ⟨⟨c,hc⟩, ?_⟩
  have hh : dist x c ≤ ((r/2 : ℝ≥0):ℝ) := by exact_mod_cast hd
  have hrR : (0:ℝ)<r := hr
  simpa only [mem_ball] using hh.trans_lt (by norm_num;linarith)

end WP.V5.Spectral.NetLowCount
