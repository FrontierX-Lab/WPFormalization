import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteGridFromPublishedRawCoding
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCoupledGridLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualMarkedIntermediateWeakLaw

/-! The compact intermediate WP sphere in Appendix Y.7. The finite
source is the same uniform-area-rooted WP law used in (Y.13). -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper
open WP.External WP.External.HyperbolicPacking

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {F : ClassicalFiniteGeometrySource}

/-- At the printed ceiling size, the original clipped WP sphere with
ambient distances and full projected area converges to the Brownian
sphere with distance scale `cWP * R / α` and its fourth-power mass
scale. Its compact law describes the same intermediate proper law
used for the large-ball coupling. -/
theorem actual_intermediate_wp_normalization_of_published_coding
    (U : ClassicalWPSource B) (hRelabel : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling U)
    (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
    (D : ∀ k, ClassicalFiniteWPDictionary B (k+1) (hs k) (U.typeData 0 ((k+1)+2) (hs k)) F)
    (hMinimum : PublishedBrownianMinimumDistanceLaw)
    (hInterior : ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      (∀ x ∈ Ioo (0:I) 1, 0 < e x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun t : I => e t) i → IsLocalMin (fun t : I => e t) j → e i ≠ e j))
    (hBC24 :
      let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
      let E (w : LifetimeLabelPaths) := originalBCContourHeightScale • w.1
      let Z (w : LifetimeLabelPaths) := (2*cWP) • w.2
      Tendsto (fun n : ℕ => (strictFiniteBCTreeProbability (n+1) (Nat.succ_pos n)).map
        (actualRawCodingObservation (n+1))) atTop
          (𝓝 (normalizedFiniteSnakeLaw.map (originalRawCodingLimit E Z))))
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α) :
    let S : ProbabilityMeasure (LifetimeLabelPaths × I) :=
      ⟨normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I), inferInstance⟩
    let LCompact (L : Ioi (0:ℝ)) := actualIntermediateCompactLawAt F R α L.val L.property
    Tendsto (fun L : ℝ => ((intermediateSize R α L : ℝ) ^ (1/4 : ℝ))/L) atTop (𝓝 (R/α)) ∧
    Tendsto (fun L : ℝ => 2 * Real.pi * ((intermediateSize R α L : ℝ) - 1) / (vWP*L^4))
      atTop (𝓝 ((cWP * R / α)^4)) ∧
    Tendsto LCompact atTop
      (𝓝 (S.map (fun p => toCompactGHP (intermediateBrownianSphere R α hR hα p)))) ∧
    ∀ᶠ L : Ioi (0:ℝ) in atTop,
      ((LCompact L).map compactToProperClass).toMeasure =
        finiteScaledProjectedProperLaw F (intermediateSize R α L.val - 1)
          L.val⁻¹ (inv_pos.mpr L.property) ((vWP * L.val^4)⁻¹).toNNReal := by
  intro S LCompact
  have hBC :=
    bcFiniteCoupledLeafGridSources_of_published_raw_coding_weak U hRelabel hs D hMinimum hInterior hBC24
  have hFinite := (actual_finite_marked_Y13_of_BC_coupled_leaf_grid_sources F
    normalizedFiniteSnakeLaw hBC).1
  have hRatios := actual_intermediate_distance_and_area_normalization R α hR hα
  have hCofinal (a : ℝ) : ∃ z : Ioi (0:ℝ), a ≤ (z : ℝ) :=
    ⟨⟨max a 1,mem_Ioi.mpr (zero_lt_one.trans_le (le_max_right a 1))⟩,le_max_left a 1⟩
  have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (Subtype.mono_coe _) hCofinal
  let _ : (atTop : Filter (Ioi (0:ℝ))).IsCountablyGenerated := by
    rw [← comap_embedding_atTop (e := (Subtype.val : Ioi (0:ℝ) → ℝ))
      (fun _ _ => Iff.rfl) hCofinal]
    infer_instance
  refine ⟨hRatios.1,hRatios.2,?_,?_⟩
  · apply tendsto_of_seq_tendsto
    intro s hs'
    exact actualIntermediateCompactLawAt_weak_of_original_finite_law F S hFinite
      R α hR hα (fun n => (s n).val) (fun n => (s n).property)
      (hVal.comp hs')
  · have hRL : Tendsto (fun L : ℝ => R * L / α) atTop atTop := by
      convert tendsto_id.const_mul_atTop (div_pos hR hα) using 1
      funext L
      change R * L / α = (R / α) * L
      ring
    have hM : Tendsto (fun L : Ioi (0:ℝ) => intermediateSize R α L.val) atTop atTop :=
      tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp (hRL.comp hVal))
    filter_upwards [hM.eventually_ge_atTop 2] with L hL
    simpa only [LCompact, actualIntermediateCompactLawAt,
      max_eq_right (by omega : 1 ≤ intermediateSize R α L.val - 1)] using
      finiteIntermediateCompactLaw_map_proper F (intermediateSize R α L.val - 1)
        (by omega) L.val L.property

end WP.V5.Brownian.BC.WPQStarClassCoupling
