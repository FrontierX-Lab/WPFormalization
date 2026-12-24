import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPTestDensity

/-! A single chart frame controls both the test form and every cutoff curvature. -/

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


namespace SmoothCurves.Metrics
variable {hr} (M : Metrics hr) (H : Height hr)

def UniformFrames (i : Idx) (p : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ p ∈ U ∧ ∃ f : V → V,
    let S := U ∩ smoothOpen hr i
    InjOn f S ∧ Bornology.IsBounded (f '' S) ∧ DifferentiableOn ℝ f S ∧
      ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x ∈ S, ∃ A : V →L[ℝ] V,
        |A.det| * |(fderiv ℝ f x).det| = 1 ∧ ‖A‖ ≤ B ∧
        ∀ j : ℕ, ‖(((M.connections.potential 0).compactForm H j).val.val i
          x).compContinuousLinearMap
          A‖ ≤ C

theorem regular_frames (i : Idx) {p : V} (hp : p ∈ (charts hr).C.chart i)
    (h : M.Cusp 0 H i p) : M.UniformFrames H i p := by
  obtain ⟨U, ho, hu, f, hf, hb, hd, B, hB, h⟩ := h
  let v := (reference hr 0).localForm i
  let w := (smoothSlice hr 0).val.val i
  let T := ‖v p‖ + ‖w p‖ + 1
  have hT : 0 ≤ T := by unfold T; positivity
  have hh : ContinuousAt v p := ((reference hr 0).smooth i).continuousOn.continuousAt
    (((charts hr).C.chartOpen i).mem_nhds hp)
  have he : ContinuousAt w p := ((charts hr).C.smoothAt (smoothSlice hr 0).val i hp).continuousAt
  obtain ⟨W, hs, hw, hW⟩ := mem_nhds_iff.mp ((ho.eventually_mem hu).and
    ((hh.norm.add he.norm).eventually (gt_mem_nhds (lt_add_one _))))
  have hi : W ∩ smoothOpen hr i ⊆ U ∩ smoothOpen hr i :=
    fun _ hx => ⟨(hs hx.1).1, hx.2⟩
  let R := B + T * B ^ 2 + B * (B + T * B ^ 1)
  obtain ⟨C, hC, hc⟩ := Gauge.transition_bound
  refine ⟨W, hw, hW, f, hf.mono hi, hb.subset (image_mono hi), hd.mono hi,
    B, R + (2 * (C * R) + R), hB, by unfold R; positivity, ?_⟩
  intro x hx
  obtain ⟨A, hA, ha, hm, hl, hn⟩ := h x (hi hx)
  have ht : ‖v x‖ + ‖w x‖ ≤ T := le_of_lt (hs hx.1).2
  have hj {r : ℕ} (θ : Alt d₀ r) (hθ : ‖θ‖ ≤ T) :
      ‖θ.compContinuousLinearMap A‖ ≤ T * B ^ r := by
    refine (θ.norm_compContinuousLinearMap_le A).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul hθ (pow_le_pow_left₀ (norm_nonneg _) ha _) (by positivity) hT
  have hv := hj (v x) ((le_add_of_nonneg_right (norm_nonneg _)).trans ht)
  have hk := hj (w x) ((le_add_of_nonneg_left (norm_nonneg _)).trans ht)
  refine ⟨A, hA, ha, fun j => (M.gauge 0 H).regular_bound hC hc 0 j i hx.2 A ?_ ?_ ?_⟩
  · exact hk.trans ((le_add_of_nonneg_left hB).trans (le_add_of_nonneg_right (by positivity)))
  · change ‖(extDeriv ((M.connections.potential 0).difference i) x).compContinuousLinearMap A‖ ≤ _
    rw [Potential.derivative _ i hx.2, M.connections.derivative 0 i hx.2]
    let D := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ) A
    change ‖D (M.curvature 0 i x - w x)‖ ≤ _
    rw [map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add hm hk).trans
      (le_add_of_nonneg_right (by positivity)))
  let D := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 1) (F := ℝ) A
  change ‖(fderiv ℝ (H.value i) x).comp A‖ *
    ‖D ((M.connections.potential 0).form i x - v x)‖ ≤ _
  rw [map_sub]
  exact (mul_le_mul hl ((norm_sub_le _ _).trans (add_le_add hn hv)) (norm_nonneg _) hB).trans
    (le_add_of_nonneg_left (by positivity))

end SmoothCurves.Metrics
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
