import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakLocal

/-! Splitting compactly supported tests under an arbitrary open cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


def Test (χ : E → ℝ) (U : Set E) :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U

theorem split_test {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {χ : E → ℝ} (hχ : Test χ (U ∪ V)) :
    ∃ f g : E → ℝ, Test f U ∧ Test g V ∧ χ = f + g := by
  obtain ⟨h, hk, hs⟩ := hχ
  have ha := (isClosed_tsupport χ).sdiff hu
  have hb := (isClosed_tsupport χ).sdiff hv
  have hd : Disjoint (tsupport χ \ U) (tsupport χ \ V) := by
    rw [disjoint_left]
    exact fun x hx hy => (hs hx.1).elim hx.2 hy.2
  obtain ⟨b, hb', _, h₀, h₁⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := ⊤) ha hb hd
  let q := fun x => 2 * b x - 1 / 2
  let ρ := Real.smoothTransition ∘ q
  have hq : ContDiff ℝ ∞ q := (contDiff_const.mul hb').sub contDiff_const
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp hq
  refine ⟨χ • ρ, χ • (1 - ρ), ⟨h.smul hρ, hk.smul_right, ?_⟩,
    ⟨h.smul (contDiff_const.sub hρ), hk.smul_right, ?_⟩, ?_⟩
  · intro x hx
    by_contra hn
    have ht : x ∈ tsupport χ := tsupport_smul_subset_left _ _ hx
    have hl : q x < 0 := by unfold q; rw [(h₀ x).mp ⟨ht, hn⟩]; norm_num
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [hq.continuous.continuousAt.eventually (gt_mem_nhds hl)] with z hz
    change χ z * ρ z = 0
    rw [show ρ z = 0 from Real.smoothTransition.zero_of_nonpos (le_of_lt hz),
      mul_zero]
  · intro x hx
    by_contra hn
    have ht : x ∈ tsupport χ := tsupport_smul_subset_left _ _ hx
    have hl : 1 < q x := by unfold q; rw [(h₁ x).mp ⟨ht, hn⟩]; norm_num
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [hq.continuous.continuousAt.eventually (lt_mem_nhds hl)] with z hz
    change χ z * (1 - ρ z) = 0
    rw [
      show ρ z = 1 from Real.smoothTransition.one_of_one_le (le_of_lt hz),
      sub_self, mul_zero]
  · ext x
    change χ x = χ x * ρ x + χ x * (1 - ρ x)
    ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
