import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRegularChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNCuspLimit

/-! Local L¹ control of the top density suffices without a pointwise coordinate estimate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


namespace Gauge

variable {hr} (G : Gauge hr) (L : Fin n → ℝ) {m : ℕ} (W : (domains hr).FiniteCover m)


def AreaBound (i : Idx) (p : V) : Prop :=
  ∃ b : V → ℝ, ∃ U : Set V, IsOpen U ∧ p ∈ U ∧ IntegrableOn b (U ∩ smoothOpen hr i) ∧
    ∀ x ∈ U ∩ smoothOpen hr i, ∀ j, ‖liouville ((regular hr L (G.truncate j)).val.val i x)‖ ≤ b x

theorem area_envelope (i : Idx) (p : V) (h : G.AreaBound L i p) : G.LocalEnvelope L i p := by
  obtain ⟨b,U,ho,hp,hb,hd⟩ := h
  have hs : MeasurableSet (U ∩ smoothOpen hr i) :=
    (ho.inter (smooth_open hr i)).measurableSet
  refine ⟨_,(integrable_indicator_iff hs).mpr hb.norm,
    indicator_nonneg (fun _ _ => norm_nonneg _),?_⟩
  filter_upwards [ho.mem_nhds hp] with x hx₁ hx₂ j
  rw [indicator_of_mem (show x ∈ U ∩ smoothOpen hr i from ⟨hx₁,hx₂⟩)]
  exact (hd x ⟨hx₁,hx₂⟩ j).trans (le_abs_self _)

theorem area_support (w : Cutoff (domains hr))
    (h : ∀ p ∈ w.realSupport, p ∉ smoothOpen hr w.target → G.AreaBound L w.target p) :
    ∃ b : V → ℝ, Integrable b ∧ (∀ x, 0 ≤ b x) ∧ ∀ x ∈ smoothPart hr w, ∀ j : ℕ,
      ‖liouville ((regular hr L (G.truncate j)).val.val w.target x)‖ ≤ b x := by
  classical
  have he (p : w.realSupport) : G.LocalEnvelope L w.target p := by
    by_cases hp : p.val ∈ smoothOpen hr w.target
    · exact G.envelope L _ (G.interior_bound L _ hp)
    exact G.area_envelope L _ _ (h p p.2 hp)
  choose b hi hn hh using he
  obtain ⟨t,ht⟩ := w.compactReal.elim_nhds_subcover' _ (fun x hx => hh ⟨x,hx⟩)
  refine ⟨fun x => ∑ p ∈ t, b p x,integrable_finsetSum _ fun p _ => hi p,
    fun x => Finset.sum_nonneg fun p _ => hn p x,?_⟩
  intro y hy j
  obtain ⟨p,hp⟩ := mem_iUnion.mp (ht hy.1)
  obtain ⟨hp,hpy⟩ := mem_iUnion.mp hp
  exact (hpy hy.2 j).trans (Finset.single_le_sum (f := fun p => b p y) (fun p _ => hn p y) hp)


theorem area_limit (h : ∀ i, ∀ p ∈ (W.piece i).realSupport,
    p ∉ smoothOpen hr (W.piece i).target → G.AreaBound L (W.piece i).target p) :
    SmoothLimit hr W (G.profile W L) L := by
  refine ⟨fun i => G.limit_measurable L _,G.truncate,G.profile_tendsto W L,?_⟩
  intro i
  let u := W.normalized (comparisons hr) i
  obtain ⟨b,hb,hn,he⟩ := G.area_support L (W.piece i) (h i)
  obtain ⟨c,hc⟩ := u.compactReal.exists_bound_of_continuousOn u.smoothReal.continuous.continuousOn
  refine ⟨_,hb.const_mul |c|,?_⟩
  intro j
  filter_upwards [smooth_full hr (W.piece i)] with z hz
  rw [weighted_eq]
  by_cases he' : u.realWeight z = 0
  · rw [he',zero_mul,norm_zero]
    exact mul_nonneg (abs_nonneg _) (hn _)
  have hw : (W.piece i).realWeight z ≠ 0 := by
    intro hw
    apply he'
    change (W.piece i).realWeight z / _ = 0
    rw [hw,zero_div]
  rw [chart_density hr W _ _ _ hw,norm_mul]
  exact mul_le_mul ((hc _ (u.supportReal he')).trans (le_abs_self c))
    (he z (hz ((W.piece i).supportReal hw)) j) (norm_nonneg _) (abs_nonneg _)


end Gauge

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
