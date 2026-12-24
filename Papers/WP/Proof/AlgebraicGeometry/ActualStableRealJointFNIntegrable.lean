import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNGeometric

/-! Integrability of the weighted limiting density follows from finite physical volume. -/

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

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


namespace Identification

variable (J : Identification g C) {m : ℕ} (W : (domains hr).FiniteCover m)
  (α : Fin m → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)

include O in
theorem integrable (h : J.InCoordinates hr F W α) (hm : ∀ i, Measurable (derivativeDensity α i))
    (hν : ν univ ≠ ⊤) (i : Fin m) :
    Integrable (weighted (comparisons hr) W (derivativeDensity α) i) := by
  let π := J.points hr F O W
  let v := weighted (comparisons hr) W (derivativeDensity α)
  let S (i : Fin m) := smoothOpen hr (W.piece i).target
  have hu : Uniformizes F O π α S := by
    intro a i y hy h'
    apply packet_of_parametrized F O a _ _ _ h'
    obtain ⟨u,hc,he,hg⟩ := h i y hy
    refine ⟨u,hc,?_,hg⟩
    filter_upwards [he,(smooth_open hr _).eventually_mem hy] with z hz hz'
    rw [show π i z = _ from J.point_eq hr F O hz']
    exact hz.choose_spec
  have hπ := measurable_of_packets F O π α S
    (fun i => (smooth_open hr (W.piece i).target).measurableSet) hu
    (BorderedWP.forgetMarking P L (O.centre 0)) (fun _ _ hy => J.point_off hr F O hy)
  have hc : Compares hr F O W π α := by
    refine compares_of_markings hr F O W _ α _ hπ (fun i => smooth_measurable hr (W.piece i))
      (fun i => inter_subset_left) ?_ (J.classified hr F O W) ?_
    · intro i
      filter_upwards [smooth_full hr (W.piece i)] with y hy h'
      exact hy ((W.normalized (comparisons hr) i).supportReal h')
    intro a i y hy h'
    exact hu a i y hy.2 h'
  have hR : Registered hr F O W π (derivativeDensity α) := by
    intro a
    obtain ⟨U,hU⟩ := hc a
    exact ⟨U.registration hr W hU⟩
  have hn := registered_nonneg hr F O W hR i
  have hv : Measurable (v i) := weighted_measurable _ _ hm i
  refine ⟨hv.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  have hν' := lt_top_iff_ne_top.mpr hν
  rw [measured hr F O W hπ hm hR, push, Measure.finsetSum_apply] at hν'
  have ht := (Finset.single_le_sum
    (f := fun k => ((volume.withDensity (fun z => ENNReal.ofReal (v k z))).map (π k)) univ)
    (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt hν'
  rw [Measure.map_apply (hπ i) MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at ht
  exact ht

end Identification

theorem finite (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    actualWPStableMeasure g n hr L hL univ ≠ ⊤ := by
  rw [← map_actualWPStableModuliEquiv,
    Measure.map_apply (actualWPStableModuliEquiv g n L hr hL).measurable MeasurableSet.univ,
    preimage_univ]
  exact actualWPModuliMeasure_finite g n L hr hL

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
