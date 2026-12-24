import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarPrefactor
import Papers.WP.Proof.Analysis.V5NormalizedRadius.ScalarRadiusGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
namespace WP.V5.Stage1.ParentBudget
open Set Filter WP.RandomGeometry

/-- The literal original parent saddle satisfies its exact model-center
equation. No density or expected-mean identity is supplied as a premise. -/
theorem actual_parent_center (g n : ℕ) (hg : 1≤g) (hn : 2≤n) :
    (n : ℝ)-1=(2*(g : ℝ)-1)*Psi (primitiveSaddleX g n) := by
  have hgr : (1 : ℝ)≤g := by exact_mod_cast hg
  have hh : 0<2*(g : ℝ)-1 := by linarith
  have hm : 0<((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  have hs := Analysis.physicalDensitySaddle_spec (((n-1 : ℕ) : ℝ)/(2*(g : ℝ)-1)) (div_pos hm hh)
  have he : XR (densityY (2*(((n-1 : ℕ) : ℝ)/(2*(g : ℝ)-1))))=primitiveSaddleX g n := by
    unfold primitiveSaddleX
    congr 2
    ring
  rw [he] at hs
  rw [hs.2,mul_div_cancel₀ _ hh.ne',Nat.cast_sub (by omega),Nat.cast_one]

/-- Full compact parent membership PRODUCES both density comparison
constants, including a positive lower bound. This removes a separate
n=O(g) or g=O(n) premise in source-leading/nonleading comparisons. -/
theorem compact_parent_density_budget (a b : ℝ) (ha : 0<a) (hb : b<xCritical) :
    ∃ c N : ℝ, 0<c ∧ 0<N ∧ ∀ g n : ℕ, 1≤g → 2≤n → primitiveSaddleX g n∈Icc a b →
      c*(g : ℝ)≤(n : ℝ) ∧ (n : ℝ)≤N*(g : ℝ) := by
  by_cases hab : a≤b
  · have haI : a∈Ioo (0 : ℝ) xCritical := ⟨ha,hab.trans_lt hb⟩
    have hbI : b∈Ioo (0 : ℝ) xCritical := ⟨ha.trans_le hab,hb⟩
    have hPa := WP.V5.Stage1.NormalizedRadius.actual_mean_pos a haI
    have hPb := WP.V5.Stage1.NormalizedRadius.actual_mean_pos b hbI
    refine ⟨Psi a,2*Psi b+1,hPa,by positivity,?_⟩
    intro g n hg hn hx
    have hxI := general_planar_saddle_mem g n hg hn
    have hlow := Analysis.Psi_strictMonoOn.monotoneOn haI hxI hx.1
    have hupp := Analysis.Psi_strictMonoOn.monotoneOn hxI hbI hx.2
    have he := actual_parent_center g n hg hn
    have hgr : (1 : ℝ)≤g := by exact_mod_cast hg
    have hh : 0≤2*(g : ℝ)-1 := by linarith
    have hlo := mul_le_mul_of_nonneg_left hlow hh
    have hup := mul_le_mul_of_nonneg_left hupp hh
    constructor <;> nlinarith
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro g n hg hn hx
    exact False.elim (hab (hx.1.trans hx.2))

end WP.V5.Stage1.ParentBudget
